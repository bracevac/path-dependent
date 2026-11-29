import Coercions.FC.Frontend.Surface
import Coercions.FC.Frontend.Notation
import Coercions.FC.Frontend.Ann
import Coercions.FC.Frontend.Resolve
import Coercions.FC.Frontend.Decide
import Coercions.FC.Frontend.Fuel
import Coercions.FC.Frontend.Reason
import Coercions.FC.Frontend.Look
import Coercions.FC.Frontend.Sub
import Coercions.FC.Frontend.Alg
import Coercions.FC.Frontend.Limit
import Coercions.FC.Frontend.Avoid
import Coercions.FC.Frontend.Typer
import Coercions.FC.Frontend.Elab
import Coercions.FC.Frontend.Step
import Coercions.FC.Frontend.StepFC
import Coercions.FC.Frontend.Pipeline
import Coercions.FC.Frontend.Pretty
import Coercions.FC.Frontend.Examples
import Coercions.FC.Frontend.Scala
import Coercions.FC.Frontend.ScalaTests
import Coercions.FC.Frontend.ScalaCmd

/-!
# The vanilla front end

The root of the `Frontend` library.  It imports the modules of
`lean/Coercions/Frontend/`.  The typer follows the Scala 3 compiler on DOT-MNF,
and the frozen trees it builds on are unchanged.

* `Surface` is the named syntax the elaborator produces, with the label table
  that interns names as labels, and the command `#assert_no_wf`, which fails if
  a namespace uses well-founded recursion.
* `Notation` is the syntax of the paper's notation: the entry points `dotTy%`,
  `dot%` and `dotDefs%`.  A type member is written `{type A = T}`.  Importing it
  makes `type` a keyword.
* `Ann` is `ATm` and `ADefs`, DOT-MNF terms with the self type of an object
  literal and the optional result type of a `let`.  Erasure to `DotMNF.Tm`
  drops exactly those two.  It also holds `PTm` and `PDefs`, the partial terms
  whose lambda domains, self types and field types may be empty.
* `Resolve` is the resolvers from surface syntax to partial terms and to `ATm`,
  total on scoped, well labelled programs.  Let insertion has no semantic
  statement.
* `Decide` is the side conditions the typer computes: distinct labels of a
  definition block, and strengthening, the inverse of `DotMNF.Ty.weaken`.
* `Fuel` is the tank, the one fuel of a typing.  A goal that finds it short
  marks it, and a marked tank is the recursion limit (the compiler's
  `RecursionOverflow`), never a rejection by the rules.  The run fails a goal
  that repeats a pending one.  For a step that is framed and dominated, a run
  that ends unmarked gives the same answer with more fuel (`run_frame`) and a
  larger index (`run_index`), and the cut loses no success (`cut_complete`).
* `Reason` is why a program is rejected: a missing parameter type, a cyclic
  reference, a definition that needs a written type, candidates with no least
  type, a reason of the typer, a mismatch, or the recursion limit.  It is
  generic in the label type and in the typer's reasons, and imports only
  Lean core.  `Reason.top` picks the one a rejection reports.
* `Look` is the cost of a goal, `cost k = k + 1`, `defaultFuel = 2 ^ 15`, and
  member lookup on demand, after `Types.findMember`.  It returns every member
  it finds, each with its derivation, since DOT-MNF cannot merge two members.
  A key that repeats along a branch has no answer.
* `Sub` is the subtyping algorithm.  Its goals are `S <: T` and a variable seen
  at `V` having type `T`.  The alternatives follow `TypeComparer`, and each
  emits the DOT-MNF derivation.  An answer stays at more fuel (`sub?_mono`,
  `var?_mono`).
* `Alg` is the judgment `Alg`, one constructor per alternative, with no fuel.
  Completeness holds up to the recursion limit (`sub?_complete`,
  `var?_complete`), so an unmarked rejection means `Alg` derives no such goal
  (`sub?_reject`, `var?_reject`).  The form "some fuel suffices" is false,
  since an alternative that never ends, tried first, marks every tank
  (`LP_alg`).
* `Limit` is the goals that end at the recursion limit, checked at
  `defaultFuel`.
* `Avoid` approximates the type of a `let` body by one free of the binder, as
  `TypeOps.avoid` does.  A type that does not mention the binder comes back
  strengthened (`avoidLet_strengthen`).
* `Typer` is the typer.  It threads one tank through every goal, returns a list
  of candidates with their derivations, and keeps every choice.  A typing that
  ends unmarked gives the same verdict at more fuel (`synthTop?_mono`,
  `synthTop?_stable`).  It has no completeness theorem.
* `Elab` is the elaborator in front of the typer.  It fills the empty slots of
  a partial term: a lambda's domain from the function part of its goal, or
  from the callee of a body `g x` when the goal has none, a call argument's
  goal from the dominant formal of the callee, a literal's self type from a
  `μ` goal.  A term with no empty slot goes to the typer as it is, so a
  program with every slot written is the typer's, at the same fuel
  (`elabF_toI`, `elabChkF_toI`).  The elaborator is framed (`elabF_framed`),
  and a lambda whose body has no empty slot is the typer's check of the filled
  lambda (`lam_fill_full`).  `formSelfF` forms a literal's self type from its
  definitions, in rounds that type each field without a written type at its
  least candidate, and names the cyclic reference when a round types nothing.
  A literal without a self type and without a `μ` goal is filled at the formed
  self type and typed by the object clause of the typer
  (`obj_none_landed`).
* `Step` is the DOT-MNF machine as a structural function, with agreement with
  the frozen step relation in both directions.
* `StepFC` is the FCdot machine as a function.  It takes the fuel of the frozen
  head form normalizer, and agreement with the relation is soundness at every
  fuel, monotonicity in the fuel, and completeness for some fuel.
* `Pipeline` is `compileE`, which resolves a program to a partial term and
  elaborates it at the fuel of a `Budget`, returning the fill with its
  derivation or the reason it is rejected, `compile`, the same without the
  reason, and `compileAndRun`, which then runs the machine.  Five theorems
  say what a compiled program is worth: the target checker accepts the
  translation of the derivation, the translation erases to the source term,
  every reachable state is final or steps, none is stuck, and the driver never
  answers at a stuck state.  `compile_checks_get` restates the first for a
  program that compiles.  A program with every slot written compiles as the
  typer's synthesis (`compile_full`), the fill agrees with every written slot
  (`compileE_fills`), a reason that names a slot comes only from a program
  with an empty slot (`compileE_slot`), and an elaboration that ends unmarked
  gives the same verdict at more fuel (`elabTop?_mono`, `elabTop?_stable`).
  At the sites where the elaborator runs the typer's own clause on the filled
  term, inference loses nothing: a program whose canonical fill the typer
  accepts elaborates to that fill from some fuel on (`elab_complete_direct`,
  `compile_complete_direct`).
* `Pretty` is an unparser into the paper's notation for surface, partial,
  annotated and frozen syntax and for machine states, and a printer of the
  reasons of a rejection.  The frozen inductives have no `Repr`, so this is
  how a type, a term or a state is read.  It has no theorem.
* `Examples` takes the programs through the front end at `defaultFuel`, each
  verdict a `decide +kernel` theorem.  Accepted programs have `Ek_type` and
  `Ek_checks`.  Rejected programs have `Ek_rejected`, and `Ek_not_alg` where the
  rejection is at one subtyping goal.  Programs at the recursion limit have
  `Ek_limit`.  Each program is also erased in four ways, its lambda domains,
  its self types, the domains of its lambda arguments, or the last two, and
  each erased program has its verdict with the reason or the type and fuel
  (`Ek_erased`).  Seven erased programs compile to their written forms by
  `compile_complete_direct` (`Ek_complete`), and two show where completeness
  fails, at an ascription and at a call argument.
* `Scala` reads a `.scala` file of the vanilla subset into a surface term
  (plan IX).  `ofScala` maps the tree of the shared reader to an `STm`, and
  refuses capture syntax, a prelude and any header but the one import.  `table`
  numbers the member names of the file.  `outcome` parses, checks, translates
  and compiles, and answers `ok`, `rejected`, `unknown`, `limit` or `outside`.
  Its last step is the member check of S-17: a selection `x.A` in a written
  type, where the type of `x` declares no `A`, makes the file `outside`, as
  scalac refuses it (E008).
  The printers go the other way.  `toScala` prints a surface term as a Scala
  program, the inverse of `ofScala` on its image, or names why the term has no
  Scala form.  `fillToScala` prints the fill of a compiled program.
* `ScalaTests` is the tests of `Scala`: one kernel check per row of the
  mapping and per refusal, and the outcomes of the judge's programs written as
  Scala.
  The member check is tested on every example program and on four texts.
  The printers are tested by round trips in the kernel and on every example
  program, and by the fill of every example program that compiles.
* `ScalaCmd` is the only module with meta code: the commands that read Scala
  files at elaboration.  `scala_example X from "path"` adds the characters of
  a file, its term and label table, and the kernel theorem that the reader
  gives that term.  `scala_corpus x "dir"` does the same for every file of a
  corpus and adds a kernel theorem for the kind of its outcome, and a link to
  an example where a header asks for one.
-/

#assert_no_wf Frontend
