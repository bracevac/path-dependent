import Coercions.CoPDot.PDot.Reduction

/-!
# Covariant lists benchmark (syntax, client, and 11-step execution)

A covariant list module (`nil`, `cons`, `isEmpty`, `head`, `tail`) with Church Booleans in pDOT
source syntax, together with a client program that builds a singleton list and reads its head
back in 11 reduction steps, and a proof that calling `head` on `nil` diverges.
-/

namespace CoPDot.Benchmarks.CovariantLists

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)
open PDot.Source (Ty Dec Ctx Tm Val Def Defs Rhs Store Conf Red Step Reds LStep Lookups NormForm)

/-! ## Labels -/

abbrev LA : Label := .typ 0
abbrev LList : Label := .typ 1
abbrev LBool : Label := .typ 2
abbrev LT : Label := .typ 3
abbrev lIsEmpty : Label := .trm 0
abbrev lHead : Label := .trm 1
abbrev lTail : Label := .trm 2
abbrev lNil : Label := .trm 3
abbrev lCons : Label := .trm 4
abbrev lTrue : Label := .trm 5
abbrev lFalse : Label := .trm 6
abbrev lLoop : Label := .trm 7

abbrev up {t : Sig} (p : Path t) : Path (t,x) := p.rename Rename.succ

/-! ## Booleans -/

abbrev IFT {t : Sig} : Ty t :=
  .all (.rcd (.typ LA .bot .top))
    (.all (.sel (.var .here) LA)
      (.all (.sel (.var (.there .here)) LA) (.sel (.var (.there (.there .here))) LA)))

abbrev iftTrue {t : Sig} : Val t :=
  .lam (.rcd (.typ LA .bot .top))
    (.val (.lam (.sel (.var .here) LA)
      (.val (.lam (.sel (.var (.there .here)) LA) (.path (.var (.there .here)))))))

abbrev iftFalse {t : Sig} : Val t :=
  .lam (.rcd (.typ LA .bot .top))
    (.val (.lam (.sel (.var .here) LA)
      (.val (.lam (.sel (.var (.there .here)) LA) (.path (.var .here))))))

abbrev BoolImplC {t : Sig} : Ty (t,x) :=
  .and (.and (.rcd (.typ LBool IFT IFT)) (.rcd (.trm lTrue IFT))) (.rcd (.trm lFalse IFT))

abbrev boolDefs {t : Sig} : Defs (t,x) :=
  .cons (.cons (.cons .nil (.typ LBool IFT)) (.trm lTrue (.defv iftTrue)))
    (.trm lFalse (.defv iftFalse))

abbrev boolVal {t : Sig} : Val t := .new BoolImplC boolDefs

/-! ## Divergence -/

abbrev LoopC {t : Sig} : Ty (t,x) := .rcd (.trm lLoop (.all .top .bot))

abbrev loopVal {t : Sig} : Val t :=
  .new LoopC
    (.cons .nil
      (.trm lLoop (.defv (.lam .top (.app ((Path.var (.there .here)).sel lLoop) (.var .here))))))

abbrev diverge {t : Sig} : Tm (t,x) :=
  .lett (.val loopVal) (.app ((Path.var .here).sel lLoop) (.var (.there .here)))

/-! ## List types and implementation -/

abbrev ListAt {t : Sig} (b l : Path t) (L U : Ty t) (p : Path t) : Ty t :=
  .and
    (.and
      (.and (.rcd (.typ LA L U)) (.rcd (.trm lIsEmpty (.all .top (.sel (up b) LBool)))))
      (.rcd (.trm lHead (.all .top (.sel (up p) LA)))))
    (.rcd (.trm lTail (.all .top
      (.and (.sel (up l) LList) (.rcd (.typ LA .bot (.sel (up p) LA)))))))

abbrev ListC {t : Sig} (b l : Path t) (L U : Ty t) : Ty (t,x) :=
  ListAt (up b) (up l) L.weaken U.weaken (.var .here)

abbrev ListG {t : Sig} (b l : Path t) (L U : Ty t) : Ty t := .mu (ListC b l L U)
abbrev Body {t : Sig} (b l : Path t) : Ty t := ListG b l .bot .top
abbrev ListOf {t : Sig} (l : Path t) (T : Ty t) : Ty t :=
  .and (.sel l LList) (.rcd (.typ LA .bot T))

abbrev TParam {t : Sig} : Ty t := .rcd (.typ LT .bot .top)

abbrev Cons1T {t : Sig} (l u : Path t) : Ty t :=
  .all (.sel u LT)
    (.all (ListOf (up l) (.sel (up u) LT)) (ListOf (up (up l)) (.sel (up (up u)) LT)))

abbrev Cons2T {t : Sig} (l u : Path t) : Ty t :=
  .all (ListOf l (.sel u LT)) (ListOf (up l) (.sel (up u) LT))

abbrev ConsPub {t : Sig} (l : Path t) : Ty t := .all TParam (Cons1T (up l) (.var .here))

abbrev ImplAt {t : Sig} (b l : Path t) : Ty t :=
  .and (.and (.rcd (.typ LList (Body b l) (Body b l))) (.rcd (.trm lNil (ListG b l .bot .bot))))
    (.rcd (.trm lCons (ConsPub l)))

abbrev ImplC {t : Sig} (b : Path t) : Ty (t,x) := ImplAt (up b) (.var .here)

abbrev nilDefs {t : Sig} (b : Path t) : Defs (t,x) :=
  .cons
    (.cons
      (.cons (.cons .nil (.typ LA .bot))
        (.trm lIsEmpty (.defv (.lam .top (.path ((up (up b)).sel lTrue))))))
      (.trm lHead (.defv (.lam .top diverge))))
    (.trm lTail (.defv (.lam .top diverge)))

abbrev nilVal {t : Sig} (b l : Path t) : Val t := .new (ListC b l .bot .bot) (nilDefs b)

abbrev cellDefs {t : Sig} (b : Path t) (E : Ty t) (hd tl : Path t) : Defs (t,x) :=
  .cons
    (.cons
      (.cons (.cons .nil (.typ LA E.weaken))
        (.trm lIsEmpty (.defv (.lam .top (.path ((up (up b)).sel lFalse))))))
      (.trm lHead (.defv (.lam .top (.path (up (up hd)))))))
    (.trm lTail (.defv (.lam .top (.path (up (up tl))))))

abbrev cellVal {t : Sig} (b l : Path t) (E : Ty t) (hd tl : Path t) : Val t :=
  .new (ListC b l E E) (cellDefs b E hd tl)

abbrev cons2 {t : Sig} (b l u hd : Path t) : Val t :=
  .lam (ListOf l (.sel u LT))
    (.val (cellVal (up b) (up l) (.sel (up u) LT) (up hd) (.var .here)))

abbrev cons1 {t : Sig} (b l u : Path t) : Val t :=
  .lam (.sel u LT) (.val (cons2 (up b) (up l) (up u) (.var .here)))

abbrev consVal {t : Sig} (b l : Path t) : Val t :=
  .lam TParam (.val (cons1 (up b) (up l) (.var .here)))

abbrev modDefs {t : Sig} (b : Path t) : Defs (t,x) :=
  .cons
    (.cons (.cons .nil (.typ LList (Body (up b) (.var .here))))
      (.trm lNil (.defv (nilVal (up b) (.var .here)))))
    (.trm lCons (.defv (consVal (up b) (.var .here))))

abbrev listVal {t : Sig} (b : Path t) : Val t := .new (ImplC b) (modDefs b)

/-! ## Client and closed program -/

abbrev b0 {t : Sig} : Path (t,x) := .var .here
abbrev Elt {t : Sig} : Ty t := .all .top .top
abbrev eltVal {t : Sig} : Val t := .lam .top (.path (.var .here))
abbrev TArgC {t : Sig} : Ty (t,x) := .rcd (.typ LT Elt Elt)
abbrev targVal {t : Sig} : Val t := .new TArgC (.cons .nil (.typ LT Elt))

abbrev rest5 {t : Sig} : Tm ((((((t,x),x),x),x),x),x) :=
  .app ((Path.var .here).sel lHead) (.var (.there (.there (.there .here))))

abbrev rest4 {t : Sig} : Tm (((((t,x),x),x),x),x) :=
  .lett (.app (.var .here) ((Path.var (.there (.there (.there (.there .here))))).sel lNil)) rest5

abbrev rest3 {t : Sig} : Tm ((((t,x),x),x),x) :=
  .lett (.app (.var .here) (.var (.there .here))) rest4

abbrev rest2 {t : Sig} : Tm (((t,x),x),x) :=
  .lett (.app ((Path.var (.there (.there .here))).sel lCons) (.var (.there .here))) rest3

abbrev rest1 {t : Sig} : Tm ((t,x),x) := .lett (.val eltVal) rest2
abbrev client {t : Sig} : Tm (t,x) := .lett (.val targVal) rest1

/-- `let b = boolVal in let lists = listVal b in client`. -/
abbrev prog : Tm [] := .lett (.val boolVal) (.lett (.val (listVal b0)) client)

/-! ## Eleven-step execution and divergence of `nil.head` -/

abbrev K1 : Sig := ([] : Sig),x
abbrev K2 : Sig := K1,x
abbrev K3 : Sig := K2,x
abbrev K4 : Sig := K3,x
abbrev K5 : Sig := K4,x
abbrev K6 : Sig := K5,x
abbrev K7 : Sig := K6,x

abbrev b_4 : Path K4 := .var (.there (.there (.there .here)))
abbrev l_4 : Path K4 := .var (.there (.there .here))
abbrev u_4 : Path K4 := .var (.there .here)

abbrev b_5 : Path K5 := .var (.there (.there (.there (.there .here))))
abbrev l_5 : Path K5 := .var (.there (.there (.there .here)))
abbrev u_5 : Path K5 := .var (.there (.there .here))
abbrev e_5 : Path K5 := .var (.there .here)

abbrev b_6 : Path K6 := .var (.there (.there (.there (.there (.there .here)))))
abbrev l_6 : Path K6 := .var (.there (.there (.there (.there .here))))
abbrev u_6 : Path K6 := .var (.there (.there (.there .here)))
abbrev e_6 : Path K6 := .var (.there (.there .here))

abbrev b_7 : Path K7 := .var (.there (.there (.there (.there (.there (.there .here))))))
abbrev l_7 : Path K7 := .var (.there (.there (.there (.there (.there .here)))))
abbrev u_7 : Path K7 := .var (.there (.there (.there (.there .here))))
abbrev e_7 : Path K7 := .var (.there (.there (.there .here)))
abbrev xs_7 : Path K7 := .var .here

abbrev γ1 : Store K1 := Store.nil.cons boolVal
abbrev γ2 : Store K2 := γ1.cons (listVal b0)
abbrev γ3 : Store K3 := γ2.cons targVal
abbrev γ4 : Store K4 := γ3.cons eltVal
abbrev γ5 : Store K5 := γ4.cons (cons1 b_4 l_4 u_4)
abbrev γ6 : Store K6 := γ5.cons (cons2 b_5 l_5 u_5 e_5)
abbrev γ7 : Store K7 := γ6.cons (cellVal b_6 l_6 (.sel u_6 LT) e_6 (l_6.sel lNil))

abbrev c0 : Conf := ⟨[], .nil, prog⟩
abbrev c1 : Conf := ⟨K1, γ1, .lett (.val (listVal b0)) client⟩
abbrev c2 : Conf := ⟨K2, γ2, client⟩
abbrev c3 : Conf := ⟨K3, γ3, rest1⟩
abbrev c4 : Conf := ⟨K4, γ4, rest2⟩
abbrev c5 : Conf := ⟨K4, γ4, .lett (.val (cons1 b_4 l_4 u_4)) rest3⟩
abbrev c6 : Conf := ⟨K5, γ5, rest3⟩
abbrev c7 : Conf := ⟨K5, γ5, .lett (.val (cons2 b_5 l_5 u_5 e_5)) rest4⟩
abbrev c8 : Conf := ⟨K6, γ6, rest4⟩
abbrev c9 : Conf :=
  ⟨K6, γ6, .lett (.val (cellVal b_6 l_6 (.sel u_6 LT) e_6 (l_6.sel lNil))) rest5⟩
abbrev c10 : Conf := ⟨K7, γ7, rest5⟩
abbrev c11 : Conf := ⟨K7, γ7, .path e_7⟩

theorem look_cons : LStep γ4 (.defp (l_4.sel lCons)) (.defv (consVal b_4 l_4)) :=
  .lookup_sel_v (T := ImplC b_4) (ds := modDefs b_4)
    (r := .defv (consVal (up b_4) (.var .here))) .lookup_var rfl

theorem look_head : LStep γ7 (.defp (xs_7.sel lHead)) (.defv (.lam .top (.path (up e_7)))) :=
  .lookup_sel_v (T := ListC b_7 l_7 (.sel u_7 LT) (.sel u_7 LT))
    (ds := cellDefs b_7 (.sel u_7 LT) e_7 (l_7.sel lNil))
    (r := .defv (.lam .top (.path (up (up e_7))))) .lookup_var rfl

theorem prog_run : Reds c0 c11 :=
  .step ⟨_, .red_let_val⟩
  (.step ⟨_, .red_let_val⟩
  (.step ⟨_, .red_let_val⟩
  (.step ⟨_, .red_let_val⟩
  (.step ⟨_, .red_let_tgt
      (.red_app (T := TParam) (t := .val (cons1 (up b_4) (up l_4) (.var .here)))
        (.step look_cons .refl))⟩
  (.step ⟨_, .red_let_val⟩
  (.step ⟨_, .red_let_tgt
      (.red_app (T := .sel u_5 LT) (t := .val (cons2 (up b_5) (up l_5) (up u_5) (.var .here)))
        (.step .lookup_var .refl))⟩
  (.step ⟨_, .red_let_val⟩
  (.step ⟨_, .red_let_tgt
      (.red_app (T := ListOf l_6 (.sel u_6 LT))
        (t := .val (cellVal (up b_6) (up l_6) (.sel (up u_6) LT) (up e_6) (.var .here)))
        (.step .lookup_var .refl))⟩
  (.step ⟨_, .red_let_val⟩
  (.step ⟨_, .red_app (T := .top) (t := .path (up e_7)) (.step look_head .refl)⟩ .refl))))))))))

theorem prog_end :
    c11.tm = .path e_7 ∧ NormForm c11.tm ∧ γ7.get (.there (.there (.there .here))) = eltVal :=
  ⟨rfl, .nf_path, rfl⟩

theorem look_nil : LStep γ7 (.defp (l_7.sel lNil)) (.defv (nilVal b_7 l_7)) :=
  .lookup_sel_v (T := ImplC b_7) (ds := modDefs b_7)
    (r := .defv (nilVal (up b_7) (.var .here))) .lookup_var rfl

abbrev loopConf {t : Sig} (γ : Store t) (q : Path (t,x)) : Conf :=
  ⟨(t,x), γ.cons loopVal, .app ((Path.var .here).sel lLoop) q⟩

theorem loop_step {t : Sig} (γ : Store t) (q : Path (t,x)) :
    Step (loopConf γ q) (loopConf γ q) :=
  ⟨_, .red_app (T := .top) (t := .app ((Path.var (.there .here)).sel lLoop) (.var .here))
    (.step (.lookup_sel_v (T := LoopC)
      (ds := .cons .nil
        (.trm lLoop
          (.defv (.lam .top (.app ((Path.var (.there .here)).sel lLoop) (.var .here))))))
      (r := .defv (.lam .top (.app ((Path.var (.there .here)).sel lLoop) (.var .here))))
      .lookup_var rfl) .refl)⟩

theorem reds_fixed {c : Conf} (hc : ∀ c', Step c c' → c' = c) {d : Conf} (h : Reds c d) :
    d = c := by
  induction h with
  | refl => rfl
  | step hs _ ih =>
      have := hc _ hs
      subst this
      exact ih hc

theorem loop_diverges {t : Sig} (γ : Store t) (q : Path (t,x)) {d : Conf}
    (h : Reds (loopConf γ q) d) : d = loopConf γ q ∧ ¬ NormForm d.tm := by
  have hd : d = loopConf γ q :=
    reds_fixed (fun c' hs => by
      obtain ⟨_, h1⟩ := hs
      obtain ⟨_, h2⟩ := loop_step γ q
      exact (Red.det h1 h2).1) h
  subst hd
  exact ⟨rfl, fun hn => nomatch hn⟩

theorem nil_head_run :
    Reds ⟨K7, γ7, .app ((l_7.sel lNil).sel lHead) e_7⟩ (loopConf γ7 (up e_7)) :=
  .step
    ⟨_, .red_app (T := .top) (t := diverge)
      (.step (.lookup_sel_v (r := .defv (.lam .top diverge)) look_nil rfl) .refl)⟩
    (.step ⟨_, .red_let_val⟩ .refl)

theorem nil_head_diverges {d : Conf}
    (h : Reds (loopConf γ7 (up e_7)) d) : d = loopConf γ7 (up e_7) ∧ ¬ NormForm d.tm :=
  loop_diverges γ7 (up e_7) h

end CoPDot.Benchmarks.CovariantLists
