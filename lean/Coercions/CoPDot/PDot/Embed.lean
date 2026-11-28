import Coercions.CoPDot.PDot.Union

/-!
# Embedding pinned pDOT syntax into pDOT∨

Constructor-for-constructor inclusion from `PDot.Source` into `PDotU`.
-/

namespace PDotU

open Paths.FCdot (Sig BVar Kind Label Rename Path PathSubst)

mutual
def ofTy : PDot.Source.Ty s → Ty s
  | .top => .top
  | .bot => .bot
  | .rcd D => .rcd (ofDec D)
  | .and T U => .and (ofTy T) (ofTy U)
  | .sel p A => .sel p A
  | .mu T => .mu (ofTy T)
  | .all S T => .all (ofTy S) (ofTy T)
  | .sngl p => .sngl p
def ofDec : PDot.Source.Dec s → Dec s
  | .typ A S U => .typ A (ofTy S) (ofTy U)
  | .trm a T => .trm a (ofTy T)
end

mutual
def ofTm : PDot.Source.Tm s → Tm s
  | .val v => .val (ofVal v)
  | .app p q => .app p q
  | .lett t u => .lett (ofTm t) (ofTm u)
  | .path p => .path p
def ofVal : PDot.Source.Val s → Val s
  | .new T ds => .new (ofTy T) (ofDefs ds)
  | .lam T t => .lam (ofTy T) (ofTm t)
def ofDef : PDot.Source.Def s → Def s
  | .typ A T => .typ A (ofTy T)
  | .trm a r => .trm a (ofRhs r)
def ofDefs : PDot.Source.Defs s → Defs s
  | .nil => .nil
  | .cons ds d => .cons (ofDefs ds) (ofDef d)
def ofRhs : PDot.Source.Rhs s → Rhs s
  | .defp p => .defp p
  | .defv v => .defv (ofVal v)
end

def ofCtx : PDot.Source.Ctx s → Ctx s
  | .nil => .nil
  | .cons G T => .cons (ofCtx G) (ofTy T)
  | .consSelf G T => .consSelf (ofCtx G) (ofTy T)

def ofStore : PDot.Source.Store s → Store s
  | .nil => .nil
  | .cons γ v => .cons (ofStore γ) (ofVal v)

def ofConf (c : PDot.Source.Conf) : Conf := ⟨c.s, ofStore c.store, ofTm c.tm⟩

end PDotU
