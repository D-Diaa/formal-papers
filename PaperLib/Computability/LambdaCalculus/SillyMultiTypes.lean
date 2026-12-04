module

public import PaperLib.Computability.LambdaCalculus.MultiTypes
public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Silly Multi Type System for the Weak Silly Substitution Calculus

Quantitative intersection type derivations (`SillyMultiDerivation`) for the weak Silly
Substitution Calculus (`WeakSillyCalculus`), using standard Lean axioms: `SillyMultiDerivation`,
`HasSillyMultiType`, `Typable`, `cast`, `size`, `IsTight`, `size_ge_add`, `perm`, `swapVar`,
multiset splitting/extraction (`many_inv`, `mkSingleton`, `extractSingleton`, `mergeMulti`,
`split_multi`, `ax_inv`, `app_inv`), relevance (`support_subset_fv`, `ofv_subset_support`,
`ofv_subset_support_linear`, `eq_zero_of_isClosed`, `lam_inv`, `esub_inv`), weak-context linear
substitution (`weakCtx_linear_subst`, `weakCtx_anti_linear_subst`), quantitative subject
reduction (`rootMult_subject_reduction_exact`, `weak_subject_reduction_mult`,
`weak_subject_reduction_exp`, `weak_subject_reduction_gcVal`), correctness (`weak_correctness`,
`weak_correctness_non_gcv`), normal-form typability (`weak_normal_forms_typable`,
`isAnswer_typable_zero`), subject expansion (`weak_subject_expansion`), open completeness
(`weak_completeness`), uniform normalization (`weak_uniform_normalization`), and witnesses on
`V = ℕ`.

Corresponds 1-to-1
(`smt:` labels). All results rely solely on standard Lean axioms.
-/

public section
noncomputable section
namespace MultiTypes
open LinearSubstitutionCalculus
universe u

private theorem fin_sum_apply {V : Type u} {n : ℕ} (Γs : Fin n → TypeCtx V) (x : V) :
    (∑ i, Γs i) x = ∑ i, Γs i x := by
  induction n with | zero => simp | succ _ _ => simp [Fin.sum_univ_succ]

private theorem erase_single_ne {V : Type u} {x y : V} (h : x ≠ y) (M : MultiType) :
    (Finsupp.single x M).erase y = Finsupp.single x M := by
  classical
  ext z; by_cases hzy : z = y
  · subst hzy; simp [Finsupp.single_eq_of_ne h.symm]
  · simp [Finsupp.erase_ne hzy]

private theorem erase_single_self {V : Type u} (x : V) (M : MultiType) :
    (Finsupp.single x M).erase x = 0 := by
  classical
  ext y; by_cases hy : y = x <;> simp [hy]

private theorem erase_add_of_notMem {V : Type u} (Γ : TypeCtx V) {Δ : TypeCtx V} {y : V}
    (hy : y ∉ Δ.support) : (Γ + Δ).erase y = Γ.erase y + Δ := by
  classical
  rw [Finsupp.erase_add, TypeCtx.erase_eq_self_of_notMem_support hy]

private theorem add_apply_eq_left_of_notMem {V : Type u} {Γ Δ : TypeCtx V} {y : V}
    (hy : y ∉ Δ.support) : (Γ + Δ) y = Γ y := by simp [Finsupp.notMem_support_iff.mp hy]

/-! ### 1. Inductive Silly Multi Type Derivations -/

/-- Quantitative multi-type derivations `Γ ⊢^(m, e) t : T` for the weak Silly Substitution
Calculus, tracking multiplicative (`m`) and exponential (`e`) resource bounds. -/
inductive SillyMultiDerivation {V : Type u} [DecidableEq V] :
    ℕ → ℕ → TypeCtx V → Term V → GenericType → Type u
  | ax (x : V) (L : LinearType) :
      SillyMultiDerivation 0 1 (Finsupp.single x ({L} : MultiType)) (.var x) (.linear L)
  | many {n : ℕ} {ms es : Fin n → ℕ} {Γs : Fin n → TypeCtx V} {t : Term V}
      {Ls : Fin n → LinearType}
      (ds : ∀ i : Fin n, SillyMultiDerivation (ms i) (es i) (Γs i) t (.linear (Ls i))) :
      SillyMultiDerivation (∑ i, ms i) (∑ i, es i) (∑ i, Γs i) t
        (.multi (∑ i, ({Ls i} : MultiType)))
  | axLam (x : V) (t : Term V) : SillyMultiDerivation 0 0 0 (.lam x t) (.linear .norm)
  | app {m₁ e₁ m₂ e₂ : ℕ} {Γ Δ : TypeCtx V} {t u : Term V} {M : MultiType} {L : LinearType}
      (dt : SillyMultiDerivation m₁ e₁ Γ t (.linear (.arrow M L)))
      (du : SillyMultiDerivation m₂ e₂ Δ u (.multi (M + {.norm}))) :
      SillyMultiDerivation (m₁ + m₂ + 1) (e₁ + e₂) (Γ + Δ) (.app t u) (.linear L)
  | lam {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType} (x : V)
      (d : SillyMultiDerivation m e Γ t (.linear L)) :
      SillyMultiDerivation m e (Γ.erase x) (.lam x t) (.linear (.arrow (Γ x) L))
  | esub {m₁ e₁ m₂ e₂ : ℕ} {Γ Δ : TypeCtx V} {t u : Term V} {L : LinearType} (x : V)
      (dt : SillyMultiDerivation m₁ e₁ Γ t (.linear L))
      (du : SillyMultiDerivation m₂ e₂ Δ u (.multi (Γ x + {.norm}))) :
      SillyMultiDerivation (m₁ + m₂) (e₁ + e₂) (Γ.erase x + Δ) (.esub t x u) (.linear L)

section Judgments
variable {V : Type u} [DecidableEq V]

/-- Propositional derivability of `Γ ⊢^(m, e) t : T`. -/
def HasSillyMultiType (m e : ℕ) (Γ : TypeCtx V) (t : Term V) (T : GenericType) : Prop :=
  Nonempty (SillyMultiDerivation m e Γ t T)

/-- Unfolding lemma for `HasSillyMultiType`. -/
theorem hasSillyMultiType_def (m e : ℕ) (Γ : TypeCtx V) (t : Term V) (T : GenericType) :
    HasSillyMultiType m e Γ t T = Nonempty (SillyMultiDerivation m e Γ t T) := by rfl

/-- Characterization of `HasSillyMultiType` via existence of a derivation. -/
@[simp] theorem hasSillyMultiType_iff {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType} :
    HasSillyMultiType m e Γ t T ↔ Nonempty (SillyMultiDerivation m e Γ t T) := Iff.rfl

/-- Propositional typability `Γ ⊢ t : T` erasing the quantitative bounds `(m, e)`. -/
def Typable (Γ : TypeCtx V) (t : Term V) (T : GenericType) : Prop :=
  ∃ m e : ℕ, Nonempty (SillyMultiDerivation m e Γ t T)

/-- Unfolding lemma for `Typable`. -/
theorem typable_def (Γ : TypeCtx V) (t : Term V) (T : GenericType) :
    Typable Γ t T = ∃ m e : ℕ, Nonempty (SillyMultiDerivation m e Γ t T) := by rfl

/-- Characterization of `Typable` via existence of indices and a derivation. -/
@[simp] theorem typable_iff {Γ : TypeCtx V} {t : Term V} {T : GenericType} :
    Typable Γ t T ↔ ∃ m e : ℕ, Nonempty (SillyMultiDerivation m e Γ t T) := Iff.rfl

end Judgments

namespace SillyMultiDerivation
section Basic
variable {V : Type u} [DecidableEq V]

/-- Transport a derivation along equalities of indices, context, term, and generic type. -/
def cast {m m' e e' : ℕ} {Γ Γ' : TypeCtx V} {t t' : Term V} {T T' : GenericType}
    (hm : m = m') (he : e = e') (hΓ : Γ = Γ') (ht : t = t') (hT : T = T')
    (d : SillyMultiDerivation m e Γ t T) : SillyMultiDerivation m' e' Γ' t' T' :=
  hm ▸ he ▸ hΓ ▸ ht ▸ hT ▸ d

/-- Unfolding lemma for `SillyMultiDerivation.cast`. -/
theorem cast_def {m m' e e' : ℕ} {Γ Γ' : TypeCtx V} {t t' : Term V} {T T' : GenericType}
    (hm : m = m') (he : e = e') (hΓ : Γ = Γ') (ht : t = t') (hT : T = T')
    (d : SillyMultiDerivation m e Γ t T) :
    d.cast hm he hΓ ht hT = hm ▸ he ▸ hΓ ▸ ht ▸ hT ▸ d := by rfl

/-- Transport along reflexivity proofs is the identity. -/
@[simp] theorem cast_rfl {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : d.cast rfl rfl rfl rfl rfl = d := by rfl

/-- Structural size of a `SillyMultiDerivation` (number of non-`many` rules). -/
def size : {m e : ℕ} → {Γ : TypeCtx V} → {t : Term V} → {T : GenericType} →
    SillyMultiDerivation m e Γ t T → ℕ
  | _, _, _, _, _, .ax _ _ => 1
  | _, _, _, _, _, .many ds => ∑ i, (ds i).size
  | _, _, _, _, _, .axLam _ _ => 1
  | _, _, _, _, _, .app dt du => dt.size + du.size + 1
  | _, _, _, _, _, .lam _ d => d.size + 1
  | _, _, _, _, _, .esub _ dt du => dt.size + du.size + 1

/-- Unfolding lemma for `SillyMultiDerivation.size`. -/
theorem size_def {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : d.size = match d with
      | .ax _ _ => 1 | .many ds => ∑ i, (ds i).size | .axLam _ _ => 1
      | .app dt du => dt.size + du.size + 1 | .lam _ d' => d'.size + 1
      | .esub _ dt du => dt.size + du.size + 1 := by
  cases d <;> rfl

/-- Structural size of an axiom derivation is `1`. -/
@[simp] theorem size_ax (x : V) (L : LinearType) : (ax (V := V) x L).size = 1 := by rfl

/-- Structural size of a multi-type derivation. -/
@[simp] theorem size_many {n : ℕ} {ms es : Fin n → ℕ} {Γs : Fin n → TypeCtx V} {t : Term V}
    {Ls : Fin n → LinearType}
    (ds : ∀ i : Fin n, SillyMultiDerivation (ms i) (es i) (Γs i) t (.linear (Ls i))) :
    (many ds).size = ∑ i, (ds i).size := by rfl

/-- Structural size of an abstraction-axiom derivation is `1`. -/
@[simp] theorem size_axLam (x : V) (t : Term V) : (axLam (V := V) x t).size = 1 := by rfl

/-- Structural size of an application derivation. -/
@[simp] theorem size_app {m₁ e₁ m₂ e₂ : ℕ} {Γ Δ : TypeCtx V} {t u : Term V} {M : MultiType}
    {L : LinearType} (dt : SillyMultiDerivation m₁ e₁ Γ t (.linear (.arrow M L)))
    (du : SillyMultiDerivation m₂ e₂ Δ u (.multi (M + {.norm}))) :
    (app dt du).size = dt.size + du.size + 1 := by rfl

/-- Structural size of an abstraction derivation. -/
@[simp] theorem size_lam {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType} (x : V)
    (d : SillyMultiDerivation m e Γ t (.linear L)) : (lam x d).size = d.size + 1 := by rfl

/-- Structural size of an explicit substitution derivation. -/
@[simp] theorem size_esub {m₁ e₁ m₂ e₂ : ℕ} {Γ Δ : TypeCtx V} {t u : Term V} {L : LinearType}
    (x : V) (dt : SillyMultiDerivation m₁ e₁ Γ t (.linear L))
    (du : SillyMultiDerivation m₂ e₂ Δ u (.multi (Γ x + {.norm}))) :
    (esub x dt du).size = dt.size + du.size + 1 := by rfl

/-- Transporting a derivation preserves structural size. -/
@[simp] theorem size_cast {m m' e e' : ℕ} {Γ Γ' : TypeCtx V} {t t' : Term V} {T T' : GenericType}
    (hm : m = m') (he : e = e') (hΓ : Γ = Γ') (ht : t = t') (hT : T = T')
    (d : SillyMultiDerivation m e Γ t T) : (d.cast hm he hΓ ht hT).size = d.size := by
  subst hm he hΓ ht hT; rfl

/-- Every linear-type derivation has strictly positive structural size. -/
theorem size_pos {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) : 0 < d.size := by
  generalize hT : GenericType.linear L = T at d
  cases d with
  | many _ => cases hT
  | ax _ _ | axLam _ _ | app _ _ | lam _ _ | esub _ _ _ => simp

/-- A derivation is tight if its conclusion generic type is tight (`norm` or `{norm}`). -/
def IsTight {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (_ : SillyMultiDerivation m e Γ t T) : Prop := T.IsTight

/-- Unfolding lemma for `SillyMultiDerivation.IsTight`. -/
theorem isTight_def {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : d.IsTight = T.IsTight := by rfl

/-- Characterization of tightness for a derivation. -/
@[simp] theorem isTight_iff {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : d.IsTight ↔ T.IsTight := Iff.rfl

/-- Derivation size dominates the sum `m + e` of quantitative bounds. -/
theorem size_ge_add {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : m + e ≤ d.size := by
  induction d with
  | ax _ _ | axLam _ _ => simp
  | many ds ih =>
    simp only [size_many, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i
  | app _ _ ih₁ ih₂ | esub _ _ _ ih₁ ih₂ => simp only [size_app, size_esub]; omega
  | lam _ _ ih => simp only [size_lam]; omega

omit [DecidableEq V] in
private theorem perm_fin_sum {n : ℕ} (π : Equiv.Perm V) (Γs : Fin n → TypeCtx V) :
    ∑ i, TypeCtx.perm π (Γs i) = TypeCtx.perm π (∑ i, Γs i) := by
  ext x; simp [fin_sum_apply, TypeCtx.perm_apply]

/-- Action of a variable permutation `π` on a derivation, preserving `(m, e)` and size. -/
def perm (π : Equiv.Perm V) : {m e : ℕ} → {Γ : TypeCtx V} → {t : Term V} → {T : GenericType} →
    SillyMultiDerivation m e Γ t T → SillyMultiDerivation m e (TypeCtx.perm π Γ) (t.perm π) T
  | _, _, _, _, _, .ax x L => (ax (π x) L).cast rfl rfl (TypeCtx.perm_single π x {L}).symm
      (Term.perm_var π x).symm rfl
  | _, _, _, _, _, .many ds =>
      (many fun i => (ds i).perm π).cast rfl rfl (perm_fin_sum π _) rfl rfl
  | _, _, _, _, _, .axLam x t => (axLam (π x) (t.perm π)).cast rfl rfl (TypeCtx.perm_zero π).symm
      (Term.perm_lam π x t).symm rfl
  | _, _, _, _, _, .app dt du => (app (dt.perm π) (du.perm π)).cast rfl rfl
      (TypeCtx.perm_add π _ _).symm (Term.perm_app π _ _).symm rfl
  | _, _, _, _, _, .lam (Γ := Γ) x d => (lam (π x) (d.perm π)).cast rfl rfl
      (TypeCtx.perm_erase π x Γ).symm (Term.perm_lam π x _).symm (by simp [TypeCtx.perm_apply])
  | _, _, _, _, _, .esub (Γ := Γ) x dt du => (esub (π x) (dt.perm π)
      ((du.perm π).cast rfl rfl rfl rfl (by simp [TypeCtx.perm_apply]))).cast
      rfl rfl (by rw [TypeCtx.perm_add, TypeCtx.perm_erase]) (Term.perm_esub π _ x _).symm rfl

/-- Variable permutation preserves derivation size. -/
@[simp] theorem size_perm (π : Equiv.Perm V) {m e : ℕ} {Γ : TypeCtx V} {t : Term V}
    {T : GenericType} (d : SillyMultiDerivation m e Γ t T) : (d.perm π).size = d.size := by
  induction d with
  | ax _ _ | axLam _ _ => simp only [perm, size_cast, size_ax, size_axLam]
  | many ds ih =>
    simp only [perm, size_cast, size_many]
    exact Finset.sum_congr rfl fun i _ => ih i
  | app _ _ ih₁ ih₂ => simp only [perm, size_cast, size_app, ih₁, ih₂]
  | lam _ _ ih => simp only [perm, size_cast, size_lam, ih]
  | esub _ _ _ ih₁ ih₂ => simp only [perm, size_cast, size_esub, ih₁, ih₂]

/-- Swapping two variables `x` and `y` in a derivation. -/
def swapVar (x y : V) {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) :
    SillyMultiDerivation m e (TypeCtx.swapVar x y Γ) (t.swapVar x y) T :=
  (d.perm (Equiv.swap x y)).cast rfl rfl
    (TypeCtx.swapVar_def x y Γ).symm (Term.swapVar_apply x y t).symm rfl

/-- Unfolding lemma for `SillyMultiDerivation.swapVar`. -/
theorem swapVar_def (x y : V) {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : d.swapVar x y = (d.perm (Equiv.swap x y)).cast rfl rfl
      (TypeCtx.swapVar_def x y Γ).symm (Term.swapVar_apply x y t).symm rfl := by rfl

/-- Variable swapping preserves derivation size. -/
@[simp] theorem size_swapVar (x y : V) {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : (d.swapVar x y).size = d.size := by
  rw [swapVar_def, size_cast, size_perm]

end Basic

/-! ### 2. Multiset Splitting, Extraction, and Structural Inversion -/

section MultiOps
variable {V : Type u} [DecidableEq V]

/-- Inversion of a multi-type derivation `Γ ⊢^(m, e) t : M`. -/
theorem many_inv {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {M : MultiType}
    (d : SillyMultiDerivation m e Γ t (.multi M)) :
    ∃ (n : ℕ) (ms es : Fin n → ℕ) (Γs : Fin n → TypeCtx V) (Ls : Fin n → LinearType)
      (ds : ∀ i : Fin n, SillyMultiDerivation (ms i) (es i) (Γs i) t (.linear (Ls i))),
      m = ∑ i, ms i ∧ e = ∑ i, es i ∧ Γ = ∑ i, Γs i ∧ M = ∑ i, ({Ls i} : MultiType) ∧
        d.size = ∑ i, (ds i).size := by
  generalize hT : GenericType.multi M = T at d; cases d with
  | many ds => injection hT with hM; exact ⟨_, _, _, _, _, ds, rfl, rfl, rfl, hM, rfl⟩
  | ax _ _ | axLam _ _ | app _ _ | lam _ _ | esub _ _ _ => cases hT

/-- Lift a linear derivation `Γ ⊢^(m, e) t : L` to a singleton multi-type derivation. -/
def mkSingleton {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) : SillyMultiDerivation m e Γ t (.multi {L}) :=
  (many (n := 1) (ms := fun _ => m) (es := fun _ => e) (Γs := fun _ => Γ) (Ls := fun _ => L)
    fun _ => d).cast (Fin.sum_univ_one _) (Fin.sum_univ_one _) (Fin.sum_univ_one _) rfl
    (congrArg GenericType.multi (Fin.sum_univ_one _))

/-- Structural size of `mkSingleton d`. -/
@[simp] theorem size_mkSingleton {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) : (mkSingleton d).size = d.size := by
  rw [mkSingleton, size_cast, size_many, Fin.sum_univ_one]

private theorem card_sum_singleton {n : ℕ} (Ls : Fin n → LinearType) :
    (∑ i : Fin n, ({Ls i} : MultiType)).card = n := by rw [Multiset.card_sum]; simp

private def extractSingletonWithSize {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    {L : LinearType} (hT : T = .multi {L}) (d : SillyMultiDerivation m e Γ t T) :
    { d' : SillyMultiDerivation m e Γ t (.linear L) // d.size = d'.size } := by
  cases d with
  | @many n ms es Γs _ Ls ds =>
    injection hT with hM; have hc := congrArg Multiset.card hM
    rw [card_sum_singleton, Multiset.card_singleton] at hc; subst hc
    simp only [Fin.sum_univ_one, Multiset.singleton_inj] at hM
    refine ⟨(ds 0).cast (Fin.sum_univ_one _).symm (Fin.sum_univ_one _).symm
      (Fin.sum_univ_one _).symm rfl (congrArg GenericType.linear hM), by simp [size_cast]⟩
  | ax _ _ | axLam _ _ | app _ _ | lam _ _ | esub _ _ _ => cases hT

/-- Extract the underlying linear derivation from a singleton multi-type derivation. -/
def extractSingleton {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.multi {L})) : SillyMultiDerivation m e Γ t (.linear L) :=
  (extractSingletonWithSize rfl d).1

/-- Structural size relation for `extractSingleton`. -/
@[simp] theorem size_extractSingleton {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.multi {L})) : (extractSingleton d).size = d.size :=
  (extractSingletonWithSize rfl d).2.symm

private theorem sum_dite_fin {M : Type*} [AddCommMonoid M] (n₁ n₂ : ℕ) (f : Fin n₁ → M)
    (g : Fin n₂ → M) : (∑ i : Fin (n₁ + n₂), if h : (i : ℕ) < n₁ then f ⟨i, h⟩ else
      g ⟨i - n₁, by omega⟩) = (∑ i, f i) + (∑ i, g i) := by
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by simp [i.isLt])
    (Finset.sum_congr rfl fun i _ => by simp [show ¬ n₁ + (i : ℕ) < n₁ by omega])

/-- Merge two multi-type derivations of the same term. -/
def mergeMulti {m₁ e₁ m₂ e₂ : ℕ} {Γ₁ Γ₂ : TypeCtx V} {t : Term V} {M₁ M₂ : MultiType}
    (d₁ : SillyMultiDerivation m₁ e₁ Γ₁ t (.multi M₁))
    (d₂ : SillyMultiDerivation m₂ e₂ Γ₂ t (.multi M₂)) :
    SillyMultiDerivation (m₁ + m₂) (e₁ + e₂) (Γ₁ + Γ₂) t (.multi (M₁ + M₂)) := by
  generalize hT₁ : GenericType.multi M₁ = T₁ at d₁
  generalize hT₂ : GenericType.multi M₂ = T₂ at d₂
  cases d₁ with
  | @many n₁ ms₁ es₁ Γs₁ _ Ls₁ ds₁ =>
    cases d₂ with
    | @many n₂ ms₂ es₂ Γs₂ _ Ls₂ ds₂ =>
      injection hT₁ with hM₁; injection hT₂ with hM₂; subst hM₁ hM₂
      let ds : ∀ i : Fin (n₁ + n₂), SillyMultiDerivation
          (if h : (i : ℕ) < n₁ then ms₁ ⟨i, h⟩ else ms₂ ⟨i - n₁, by omega⟩)
          (if h : (i : ℕ) < n₁ then es₁ ⟨i, h⟩ else es₂ ⟨i - n₁, by omega⟩)
          (if h : (i : ℕ) < n₁ then Γs₁ ⟨i, h⟩ else Γs₂ ⟨i - n₁, by omega⟩) t
          (.linear (if h : (i : ℕ) < n₁ then Ls₁ ⟨i, h⟩ else Ls₂ ⟨i - n₁, by omega⟩)) :=
        fun i => if h : (i : ℕ) < n₁ then (ds₁ ⟨i, h⟩).cast (by simp [h]) (by simp [h])
          (by simp [h]) rfl (by simp [h]) else (ds₂ ⟨i - n₁, by omega⟩).cast (by simp [h])
          (by simp [h]) (by simp [h]) rfl (by simp [h])
      have hLs : (∑ i : Fin (n₁ + n₂),
          ({if h : (i : ℕ) < n₁ then Ls₁ ⟨i, h⟩ else Ls₂ ⟨i - n₁, by omega⟩} : MultiType)) =
          (∑ i, ({Ls₁ i} : MultiType)) + (∑ i, ({Ls₂ i} : MultiType)) := by
        simpa [apply_dite (fun L => ({L} : MultiType))] using
          sum_dite_fin n₁ n₂ (fun i => ({Ls₁ i} : MultiType)) (fun i => ({Ls₂ i} : MultiType))
      exact (many ds).cast (sum_dite_fin n₁ n₂ ms₁ ms₂) (sum_dite_fin n₁ n₂ es₁ es₂)
        (sum_dite_fin n₁ n₂ Γs₁ Γs₂) rfl (congrArg GenericType.multi hLs)
    | ax _ _ | axLam _ _ | app _ _ | lam _ _ | esub _ _ _ => cases hT₂
  | ax _ _ | axLam _ _ | app _ _ | lam _ _ | esub _ _ _ => cases hT₁

private theorem finset_split_sum_singleton {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → LinearType) {M₁ M₂ : MultiType} (h : ∑ i ∈ S, ({f i} : MultiType) = M₁ + M₂) :
    ∃ S₁ S₂ : Finset α, S₁ ∪ S₂ = S ∧ Disjoint S₁ S₂ ∧
      ∑ i ∈ S₁, ({f i} : MultiType) = M₁ ∧ ∑ i ∈ S₂, ({f i} : MultiType) = M₂ := by
  induction S using Finset.induction_on generalizing M₁ M₂ with
  | empty =>
    simp only [Finset.sum_empty] at h; have hc := congrArg Multiset.card h
    simp only [Multiset.card_zero, Multiset.card_add] at hc
    exact ⟨∅, ∅, by simp, by simp, by simp [Multiset.card_eq_zero.mp (by omega : M₁.card = 0)],
      by simp [Multiset.card_eq_zero.mp (by omega : M₂.card = 0)]⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases Multiset.mem_add.mp (by rw [← h]; simp : f a ∈ M₁ + M₂) with hm | hm
    · obtain ⟨M₁', rfl⟩ := Multiset.exists_cons_of_mem hm
      rcases ih (add_left_cancel (a := {f a})
        (by simpa [Multiset.singleton_add, add_assoc] using h)) with ⟨S₁, S₂, hu, hd, h₁, h₂⟩
      exact ⟨insert a S₁, S₂, by rw [Finset.insert_union, hu],
        Finset.disjoint_insert_left.mpr ⟨fun m => ha (hu ▸ Finset.mem_union_right _ m), hd⟩,
        by rw [Finset.sum_insert (fun m => ha (hu ▸ Finset.mem_union_left _ m)), h₁,
          Multiset.singleton_add], h₂⟩
    · obtain ⟨M₂', rfl⟩ := Multiset.exists_cons_of_mem hm
      rcases ih (add_left_cancel (a := {f a})
        (by simpa [Multiset.singleton_add, add_left_comm, add_assoc] using h))
        with ⟨S₁, S₂, hu, hd, h₁, h₂⟩
      exact ⟨S₁, insert a S₂, by rw [Finset.union_insert, hu],
        Finset.disjoint_insert_right.mpr ⟨fun m => ha (hu ▸ Finset.mem_union_left _ m), hd⟩,
        h₁, by rw [Finset.sum_insert (fun m => ha (hu ▸ Finset.mem_union_right _ m)), h₂,
          Multiset.singleton_add]⟩

private theorem sum_finset_equiv {α M : Type*} [AddCommMonoid M] (S : Finset α)
    (e : S ≃ Fin S.card) (f : α → M) : (∑ j : Fin S.card, f (e.symm j).1) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv e.symm (fun j => f (e.symm j).1) (fun x => f x.1) (fun _ => rfl)

private def restrictMany {n : ℕ} {ms es : Fin n → ℕ} {Γs : Fin n → TypeCtx V} {t : Term V}
    {Ls : Fin n → LinearType}
    (ds : ∀ i : Fin n, SillyMultiDerivation (ms i) (es i) (Γs i) t (.linear (Ls i)))
    (S : Finset (Fin n)) : SillyMultiDerivation (∑ i ∈ S, ms i) (∑ i ∈ S, es i) (∑ i ∈ S, Γs i)
      t (.multi (∑ i ∈ S, ({Ls i} : MultiType))) :=
  let e : S ≃ Fin S.card := S.equivFin
  (many (fun j => ds (e.symm j).1)).cast (sum_finset_equiv S e ms) (sum_finset_equiv S e es)
    (sum_finset_equiv S e Γs) rfl
    (congrArg GenericType.multi (sum_finset_equiv S e fun i => ({Ls i} : MultiType)))

/-- Split a multi-type derivation of `M₁ + M₂` into composable subderivations. -/
theorem split_multi {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {M₁ M₂ : MultiType}
    (d : SillyMultiDerivation m e Γ t (.multi (M₁ + M₂))) :
    ∃ m₁ e₁ Γ₁ m₂ e₂ Γ₂, m = m₁ + m₂ ∧ e = e₁ + e₂ ∧ Γ = Γ₁ + Γ₂ ∧
      Nonempty (SillyMultiDerivation m₁ e₁ Γ₁ t (.multi M₁)) ∧
      Nonempty (SillyMultiDerivation m₂ e₂ Γ₂ t (.multi M₂)) := by
  rcases many_inv d with ⟨n, ms, es, Γs, Ls, ds, hm, he, hΓ, hM, _⟩
  rcases finset_split_sum_singleton (Finset.univ : Finset (Fin n)) Ls hM.symm with
    ⟨S₁, S₂, hu, hd, hS₁, hS₂⟩
  exact ⟨∑ i ∈ S₁, ms i, ∑ i ∈ S₁, es i, ∑ i ∈ S₁, Γs i, ∑ i ∈ S₂, ms i, ∑ i ∈ S₂, es i,
    ∑ i ∈ S₂, Γs i, by rw [hm, ← Finset.sum_union hd, hu], by rw [he, ← Finset.sum_union hd, hu],
    by rw [hΓ, ← Finset.sum_union hd, hu],
    ⟨(restrictMany ds S₁).cast rfl rfl rfl rfl (congrArg GenericType.multi hS₁)⟩,
    ⟨(restrictMany ds S₂).cast rfl rfl rfl rfl (congrArg GenericType.multi hS₂)⟩⟩

/-- Inversion of a variable derivation `.var x : .linear L`. -/
theorem ax_inv {m e : ℕ} {Γ : TypeCtx V} {x : V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ (.var x) (.linear L)) :
    m = 0 ∧ e = 1 ∧ Γ = Finsupp.single x {L} ∧ d.size = 1 := by
  generalize ht : Term.var x = s at d; generalize hT : GenericType.linear L = T at d; cases d with
  | ax _ _ =>
    rcases Term.var_inj.mp ht with rfl; injection hT with hL; subst hL; exact ⟨rfl, rfl, rfl, rfl⟩
  | many _ => cases hT | axLam _ _ | lam _ _ => exact False.elim (Term.var_ne_lam _ _ _ ht)
  | app _ _ => exact False.elim (Term.var_ne_app _ _ _ ht)
  | esub _ _ _ => exact False.elim (Term.var_ne_esub _ _ _ _ ht)

/-- Inversion of an application derivation `.app t u : .linear L`. -/
theorem app_inv {m e : ℕ} {Γ : TypeCtx V} {t u : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ (.app t u) (.linear L)) :
    ∃ (m₁ e₁ m₂ e₂ : ℕ) (Γ₁ Δ : TypeCtx V) (M : MultiType)
      (dt : SillyMultiDerivation m₁ e₁ Γ₁ t (.linear (.arrow M L)))
      (du : SillyMultiDerivation m₂ e₂ Δ u (.multi (M + {.norm}))),
      m = m₁ + m₂ + 1 ∧ e = e₁ + e₂ ∧ Γ = Γ₁ + Δ ∧ d.size = dt.size + du.size + 1 := by
  generalize hs : Term.app t u = s at d; generalize hT : GenericType.linear L = T at d
  cases d with
  | app dt du =>
    rcases Term.app_inj.mp hs with ⟨rfl, rfl⟩; injection hT with hL; subst hL
    exact ⟨_, _, _, _, _, _, _, dt, du, rfl, rfl, rfl, rfl⟩
  | many _ => cases hT | ax _ _ => exact False.elim (Term.app_ne_var _ _ _ hs)
  | axLam _ _ | lam _ _ => exact False.elim (Term.app_ne_lam _ _ _ _ hs)
  | esub _ _ _ => exact False.elim (Term.app_ne_esub _ _ _ _ _ hs)

end MultiOps

/-! ### 3. Relevance and α-Inversion -/

section Relevance
variable {V : Type u} [DecidableEq V] [Infinite V]

/-- Every free variable in the support of a type context is a free variable of the typed term. -/
theorem support_subset_fv {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) : Γ.support ⊆ t.fv := by
  induction d with
  | ax _ _ | axLam _ _ => simp
  | @many n _ _ Γs _ _ _ ih =>
    intro z hz; by_contra hfv
    exact Finsupp.mem_support_iff.mp hz (by simp [fin_sum_apply, fun i =>
      Finsupp.notMem_support_iff.mp fun h => hfv (ih i h)])
  | app _ _ ih₁ ih₂ =>
    intro z hz; simp only [TypeCtx.support_add, Term.fv_app, Finset.mem_union] at hz ⊢
    exact hz.imp (ih₁ ·) (ih₂ ·)
  | lam _ _ ih =>
    intro z hz; simp only [Finsupp.support_erase, Term.fv_lam, Finset.mem_erase] at hz ⊢
    exact ⟨hz.1, ih hz.2⟩
  | esub _ _ _ ih₁ ih₂ =>
    intro z hz; simp only [TypeCtx.support_add, Finsupp.support_erase, Term.fv_esub,
      Finset.mem_union, Finset.mem_erase] at hz ⊢
    exact hz.imp (fun h => ⟨h.1, ih₁ h.2⟩) (ih₂ ·)

/-- Every shallow free variable of a term with a non-empty type belongs to the context support. -/
theorem ofv_subset_support {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) (hT : T ≠ .multi 0) : t.ofv ⊆ Γ.support := by
  induction d with
  | ax _ _ | axLam _ _ | lam _ _ => simp
  | @many n _ _ Γs _ _ _ ih =>
    have hn : n ≠ 0 := fun h0 => by subst h0; exact hT (by simp)
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    intro z hz; have hz0 := Finsupp.mem_support_iff.mp (ih i0 (by simp) hz)
    rw [Finsupp.mem_support_iff, fin_sum_apply]; intro hsum; apply hz0
    have hle : (Γs i0 z).card ≤ (∑ i : Fin n, Γs i z).card := by
      rw [Multiset.card_sum]
      exact Finset.single_le_sum (f := fun i => (Γs i z).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i0)
    rw [hsum, Multiset.card_zero, Nat.le_zero, Multiset.card_eq_zero] at hle; exact hle
  | app _ _ ih₁ ih₂ =>
    intro z hz; simp only [Term.ofv_app, TypeCtx.support_add, Finset.mem_union] at hz ⊢
    exact hz.imp (ih₁ (by simp) ·) (ih₂ (by simp) ·)
  | esub _ _ _ ih₁ ih₂ =>
    intro z hz; simp only [Term.ofv_esub, TypeCtx.support_add, Finsupp.support_erase,
      Finset.mem_union, Finset.mem_erase] at hz ⊢
    exact hz.imp (fun h => ⟨h.1, ih₁ (by simp) h.2⟩) (ih₂ (by simp) ·)

/-- Convenience version of `ofv_subset_support` for linear conclusions. -/
theorem ofv_subset_support_linear {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) : t.ofv ⊆ Γ.support :=
  ofv_subset_support d (by simp)

/-- Any closed derivable term has empty type context. -/
theorem eq_zero_of_isClosed {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {T : GenericType}
    (d : SillyMultiDerivation m e Γ t T) (hcl : t.IsClosed) : Γ = 0 := by
  rw [TypeCtx.eq_zero_iff_support_empty]
  exact Finset.subset_empty.mp ((Term.isClosed_iff _).mp hcl ▸ support_subset_fv d)

/-- Inversion of an abstraction derivation `.lam x t : .linear L`. -/
theorem lam_inv {m e : ℕ} {Γ : TypeCtx V} {x : V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ (.lam x t) (.linear L)) :
    (m = 0 ∧ e = 0 ∧ Γ = 0 ∧ L = .norm ∧ d.size = 1) ∨
      ∃ (Γ₁ : TypeCtx V) (L₁ : LinearType)
        (dt : SillyMultiDerivation m e Γ₁ t (.linear L₁)),
        Γ = Γ₁.erase x ∧ L = .arrow (Γ₁ x) L₁ ∧ d.size = dt.size + 1 := by
  generalize hs : Term.lam x t = s at d; generalize hT : GenericType.linear L = T at d
  cases d with
  | axLam _ _ => injection hT with hL; subst hL; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | @lam _ _ Γ₁ _ L₁ y dt =>
    injection hT with hL; subst hL
    rcases Term.lam_eq_lam_iff.mp hs.symm with ⟨rfl, rfl⟩ | ⟨hyx, hy, rfl⟩
    · exact Or.inr ⟨Γ₁, L₁, dt, rfl, rfl, rfl⟩
    · have hnot : x ∉ Γ₁.support := fun hm => hy (by simpa [hyx] using support_subset_fv dt hm)
      let dt' := (dt.swapVar y x).cast rfl rfl rfl
        (by rw [Term.swapVar_comm, Term.swapVar_swapVar]) rfl
      exact Or.inr ⟨TypeCtx.swapVar y x Γ₁, L₁, dt',
        (TypeCtx.swapVar_erase_of_notMem_support hnot).symm, by simp, by simp [dt']⟩
  | many _ => cases hT | ax _ _ => exact False.elim (Term.lam_ne_var _ _ _ hs)
  | app _ _ => exact False.elim (Term.lam_ne_app _ _ _ _ hs)
  | esub _ _ _ => exact False.elim (Term.lam_ne_esub _ _ _ _ _ hs)

/-- Inversion of an explicit substitution derivation `.esub t x u : .linear L`. -/
theorem esub_inv {m e : ℕ} {Γ : TypeCtx V} {t u : Term V} {x : V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ (.esub t x u) (.linear L)) :
    ∃ (m₁ e₁ m₂ e₂ : ℕ) (Γ₁ Δ : TypeCtx V)
      (dt : SillyMultiDerivation m₁ e₁ Γ₁ t (.linear L))
      (du : SillyMultiDerivation m₂ e₂ Δ u (.multi (Γ₁ x + {.norm}))),
      m = m₁ + m₂ ∧ e = e₁ + e₂ ∧ Γ = Γ₁.erase x + Δ ∧ d.size = dt.size + du.size + 1 := by
  generalize hs : Term.esub t x u = s at d; generalize hT : GenericType.linear L = T at d
  cases d with
  | @esub m₁ e₁ m₂ e₂ Γ₁ Δ _ _ _ y dt du =>
    injection hT with hL; subst hL
    rcases Term.esub_eq_esub_iff.mp hs.symm with ⟨rfl, ⟨rfl, rfl⟩ | ⟨hyx, hy, rfl⟩⟩
    · exact ⟨m₁, e₁, m₂, e₂, Γ₁, Δ, dt, du, rfl, rfl, rfl, rfl⟩
    · have hnot : x ∉ Γ₁.support := fun hm => hy (by simpa [hyx] using support_subset_fv dt hm)
      let dt' := (dt.swapVar y x).cast rfl rfl rfl
        (by rw [Term.swapVar_comm, Term.swapVar_swapVar]) rfl
      exact ⟨m₁, e₁, m₂, e₂, TypeCtx.swapVar y x Γ₁, Δ, dt', du.cast rfl rfl rfl rfl (by simp),
        rfl, rfl, by rw [TypeCtx.swapVar_erase_of_notMem_support hnot], by simp [dt']⟩
  | many _ => cases hT | ax _ _ => exact False.elim (Term.esub_ne_var _ _ _ _ hs)
  | axLam _ _ | lam _ _ => exact False.elim (Term.esub_ne_lam _ _ _ _ _ hs)
  | app _ _ => exact False.elim (Term.esub_ne_app _ _ _ _ _ hs)

end Relevance

/-! ### 4. Weak-Context Linear Substitution and Anti-Substitution -/

section LinearSubst
variable {V : Type u} [DecidableEq V] [Infinite V]

omit [DecidableEq V] [Infinite V] in
private theorem sum_single (x : V) {n : ℕ} (Ms : Fin n → MultiType) :
    ∑ i : Fin n, Finsupp.single x (Ms i) = Finsupp.single x (∑ i : Fin n, Ms i) := by
  ext y; rw [fin_sum_apply]
  by_cases hy : y = x <;> simp [hy, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

omit [Infinite V] in
private theorem split_multi_fin {n : ℕ} (Ms : Fin n → MultiType) {m e : ℕ} {Δ : TypeCtx V}
    {u : Term V} (d : SillyMultiDerivation m e Δ u (.multi (∑ i, Ms i))) :
    ∃ (ms es : Fin n → ℕ) (Δs : Fin n → TypeCtx V), m = ∑ i, ms i ∧ e = ∑ i, es i ∧
      Δ = ∑ i, Δs i ∧
        ∀ i, Nonempty (SillyMultiDerivation (ms i) (es i) (Δs i) u (.multi (Ms i))) := by
  induction n generalizing m e Δ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at d
    rcases many_inv d with ⟨n', _, _, _, _, _, hm, he, hΔ, hM, _⟩
    have hn' : n' = 0 := by simpa [card_sum_singleton] using (congrArg Multiset.card hM).symm
    subst hn'; exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, by simpa using hm, by simpa using he,
      by simpa using hΔ, fun i => i.elim0⟩
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at d
    rcases split_multi d with ⟨_, _, _, m₂, e₂, Δ₂, rfl, rfl, rfl, ⟨d₁⟩, ⟨d₂⟩⟩
    rcases ih (fun i => Ms i.castSucc) d₁ with ⟨ms, es, Δs, hm, he, hΔ, hd⟩
    exact ⟨Fin.snoc ms m₂, Fin.snoc es e₂, Fin.snoc Δs Δ₂,
      by rw [Fin.sum_univ_castSucc]; simp [hm], by rw [Fin.sum_univ_castSucc]; simp [he],
      by rw [Fin.sum_univ_castSucc]; simp [hΔ],
      fun i => Fin.lastCases (by simpa using ⟨d₂⟩) (fun j => by simpa using hd j) i⟩

omit [Infinite V] in
private theorem merge_multi_fin {n : ℕ} (Ms : Fin n → MultiType) (Δs : Fin n → TypeCtx V)
    {u : Term V} (h : ∀ i : Fin n, Typable (Δs i) u (.multi (Ms i))) :
    Typable (∑ i, Δs i) u (.multi (∑ i, Ms i)) := by
  induction n with
  | zero =>
    let d0 := many (n := 0) (ms := finZeroElim) (es := finZeroElim) (Γs := finZeroElim)
      (t := u) (Ls := finZeroElim) (fun i => i.elim0)
    exact ⟨0, 0, ⟨d0.cast (by simp) (by simp) (by simp) rfl (by simp)⟩⟩
  | succ n ih =>
    rcases ih (fun i => Ms i.castSucc) (fun i => Δs i.castSucc) (fun i => h i.castSucc) with
      ⟨m₁, e₁, ⟨d₁⟩⟩
    rcases h (Fin.last n) with ⟨m₂, e₂, ⟨d₂⟩⟩
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact ⟨m₁ + m₂, e₁ + e₂, ⟨mergeMulti d₁ d₂⟩⟩

private theorem sum_ne_zero_of_ne_zero {n : ℕ} (hn : 0 < n) (Ms : Fin n → MultiType)
    (hMs : ∀ i, Ms i ≠ 0) : ∑ i, Ms i ≠ 0 := by
  intro hsum; have hc := congrArg Multiset.card hsum
  rw [Multiset.card_sum, Multiset.card_zero, Finset.sum_eq_zero_iff] at hc
  exact hMs ⟨0, hn⟩ (Multiset.card_eq_zero.mp (hc ⟨0, hn⟩ (Finset.mem_univ _)))

private abbrev LinearSubstStmt (W : WeakCtx V) (x : V) (m e : ℕ) (Γ : TypeCtx V)
    (T : GenericType) : Prop :=
  ∃ (M_hole : MultiType) (Γ_rem : TypeCtx V), M_hole ≠ 0 ∧ Γ = Γ_rem + Finsupp.single x M_hole ∧
    ∀ {m_u e_u : ℕ} {Δ : TypeCtx V} {u : Term V}, Disjoint W.capturedVars u.fv →
      SillyMultiDerivation m_u e_u Δ u (.multi M_hole) → ∃ m' e' : ℕ, m' = m + m_u ∧
        e' + M_hole.card = e + e_u ∧ Nonempty (SillyMultiDerivation m' e' (Γ_rem + Δ) (W.plug u) T)

private theorem weakCtx_linear_subst_many {W : WeakCtx V} {x : V} {m e : ℕ} {Γ : TypeCtx V}
    {M : MultiType} (hM : M ≠ 0)
    (ih : ∀ {m' e' : ℕ} {Γ' : TypeCtx V} {L' : LinearType},
      SillyMultiDerivation m' e' Γ' (W.plug (.var x)) (.linear L') →
      LinearSubstStmt W x m' e' Γ' (.linear L'))
    (d : SillyMultiDerivation m e Γ (W.plug (.var x)) (.multi M)) :
    LinearSubstStmt W x m e Γ (.multi M) := by
  classical
  rcases many_inv d with ⟨n, ms, es, Γs, Ls, ds, hm, he, hΓ, hMeq, _⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hM (by simpa using hMeq)
  choose Ms Γ_rems hne hΓs hsub using fun i : Fin n => ih (ds i)
  refine ⟨∑ i, Ms i, ∑ i, Γ_rems i, sum_ne_zero_of_ne_zero hn Ms hne,
    by rw [hΓ, Finset.sum_congr rfl fun i _ => hΓs i, Finset.sum_add_distrib, sum_single],
    fun hdisj du => ?_⟩
  rcases split_multi_fin Ms du with ⟨m_us, e_us, Δs, hm_u, he_u, hΔ, hdu⟩
  choose ms' es' hms hes hds' using fun i => hsub i hdisj (Classical.choice (hdu i))
  exact ⟨∑ i, ms' i, ∑ i, es' i, by simp only [hm, hm_u, hms, Finset.sum_add_distrib],
    by simp only [Multiset.card_sum, he, he_u, ← Finset.sum_add_distrib, hes],
    ⟨(many fun i => Classical.choice (hds' i)).cast rfl rfl (by rw [Finset.sum_add_distrib, hΔ])
      rfl (congrArg GenericType.multi hMeq.symm)⟩⟩

/-- General linear substitution through a weak context `W` not capturing `x`. -/
theorem weakCtx_linear_subst {W : WeakCtx V} {x : V} {m e : ℕ} {Γ : TypeCtx V}
    {L : LinearType} (hxW : x ∉ W.capturedVars)
    (d : SillyMultiDerivation m e Γ (W.plug (.var x)) (.linear L)) :
    ∃ (M_hole : MultiType) (Γ_rem : TypeCtx V), M_hole ≠ 0 ∧ Γ = Γ_rem + Finsupp.single x M_hole ∧
      ∀ {m_u e_u : ℕ} {Δ : TypeCtx V} {u : Term V}, Disjoint W.capturedVars u.fv →
        SillyMultiDerivation m_u e_u Δ u (.multi M_hole) →
        ∃ m' e' : ℕ, m' = m + m_u ∧ e' + M_hole.card = e + e_u ∧
          Nonempty (SillyMultiDerivation m' e' (Γ_rem + Δ) (W.plug u) (.linear L)) := by
  induction W generalizing m e Γ L with
  | hole =>
    simp only [WeakCtx.plug_hole] at d ⊢; rcases ax_inv d with ⟨rfl, rfl, rfl, _⟩
    exact ⟨{L}, 0, Multiset.singleton_ne_zero L, (zero_add _).symm, fun _ du => ⟨_, _,
      (Nat.zero_add _).symm, by simp [Nat.add_comm], ⟨(extractSingleton du).cast rfl rfl
        (zero_add _).symm rfl rfl⟩⟩⟩
  | appL W₁ v ih =>
    simp only [WeakCtx.capturedVars_appL] at hxW; simp only [WeakCtx.plug_appL] at d ⊢
    rcases app_inv d with ⟨m₁, e₁, m₂, e₂, _, Δ₁, M, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih hxW dt with ⟨M_hole, Γ₁_rem, hne, rfl, hsub⟩
    refine ⟨M_hole, Γ₁_rem + Δ₁, hne, by simp [add_comm, add_left_comm], fun hdisj du => ?_⟩
    rcases hsub (by simpa using hdisj) du with ⟨m'₁, e'₁, _, _, ⟨dt'⟩⟩
    exact ⟨m'₁ + m₂ + 1, e'₁ + e₂, by omega, by omega,
      ⟨(app dt' dv).cast rfl rfl (by simp [add_comm, add_left_comm]) rfl rfl⟩⟩
  | appR s W₁ ih =>
    simp only [WeakCtx.capturedVars_appR] at hxW; simp only [WeakCtx.plug_appR] at d ⊢
    rcases app_inv d with ⟨m₁, e₁, _, _, Γ₁, _, M, ds, dw, rfl, rfl, rfl, _⟩
    rcases weakCtx_linear_subst_many (by simp) (ih hxW) dw with
      ⟨M_hole, Δ₁_rem, hne, rfl, hsub⟩
    refine ⟨M_hole, Γ₁ + Δ₁_rem, hne, by simp [add_assoc], fun hdisj du => ?_⟩
    rcases hsub (by simpa using hdisj) du with ⟨m'₂, e'₂, _, _, ⟨dw'⟩⟩
    exact ⟨m₁ + m'₂ + 1, e₁ + e'₂, by omega, by omega,
      ⟨(app ds dw').cast rfl rfl (add_assoc _ _ _).symm rfl rfl⟩⟩
  | esubL W₁ y v ih =>
    simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or] at hxW
    simp only [WeakCtx.plug_esubL] at d ⊢
    rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, _, Δ₁, dt, dv, rfl, rfl, rfl, _⟩
    rcases ih hxW.2 dt with ⟨M_hole, Γ₁_rem, hne, rfl, hsub⟩
    refine ⟨M_hole, Γ₁_rem.erase y + Δ₁, hne,
      by rw [Finsupp.erase_add, erase_single_ne hxW.1]; simp [add_comm, add_left_comm],
      fun {m_u e_u Δ u} hdisj du => ?_⟩
    rw [WeakCtx.capturedVars_esubL, Finset.disjoint_insert_left] at hdisj
    have hyΔ : y ∉ Δ.support := fun hm => hdisj.1 (support_subset_fv du hm)
    have hctx_y : (Γ₁_rem + Δ) y = (Γ₁_rem + Finsupp.single x M_hole) y := by
      simp [add_apply_eq_left_of_notMem hyΔ, Finsupp.single_eq_of_ne (Ne.symm hxW.1)]
    rcases hsub hdisj.2 du with ⟨m'₁, e'₁, _, _, ⟨dt'⟩⟩
    exact ⟨m'₁ + m₂, e'₁ + e₂, by omega, by omega,
      ⟨(esub y dt' (dv.cast rfl rfl rfl rfl (by rw [hctx_y]))).cast rfl rfl
        (by rw [erase_add_of_notMem _ hyΔ]; simp [add_comm, add_left_comm]) rfl rfl⟩⟩
  | esubR s y W₁ ih =>
    simp only [WeakCtx.capturedVars_esubR] at hxW; simp only [WeakCtx.plug_esubR] at d ⊢
    rcases esub_inv d with ⟨m₁, e₁, _, _, Γ₁, _, ds, dw, rfl, rfl, rfl, _⟩
    rcases weakCtx_linear_subst_many (by simp) (ih hxW) dw with ⟨M_hole, Δ₁_rem, hne, rfl, hsub⟩
    refine ⟨M_hole, Γ₁.erase y + Δ₁_rem, hne, by simp [add_assoc], fun hdisj du => ?_⟩
    rcases hsub (by simpa using hdisj) du with ⟨m'₂, e'₂, _, _, ⟨dw'⟩⟩
    exact ⟨m₁ + m'₂, e₁ + e'₂, by omega, by omega,
      ⟨(esub y ds dw').cast rfl rfl (add_assoc _ _ _).symm rfl rfl⟩⟩

private abbrev AntiLinearSubstStmt (W : WeakCtx V) (x : V) (Γ : TypeCtx V) (u : Term V)
    (T : GenericType) : Prop :=
  ∃ (M_hole : MultiType) (Γ_rem Δ_hole : TypeCtx V), M_hole ≠ 0 ∧ Γ = Γ_rem + Δ_hole ∧
    Typable Δ_hole u (.multi M_hole) ∧ Typable (Γ_rem + Finsupp.single x M_hole) (W.plug (.var x)) T

omit [Infinite V] in
private theorem weakCtx_anti_linear_subst_many {W : WeakCtx V} {x : V} {m e : ℕ}
    {Γ : TypeCtx V} {M : MultiType} {u : Term V} (hM : M ≠ 0)
    (ih : ∀ {m' e' : ℕ} {Γ' : TypeCtx V} {L' : LinearType},
      SillyMultiDerivation m' e' Γ' (W.plug u) (.linear L') →
      AntiLinearSubstStmt W x Γ' u (.linear L'))
    (d : SillyMultiDerivation m e Γ (W.plug u) (.multi M)) :
    AntiLinearSubstStmt W x Γ u (.multi M) := by
  classical
  rcases many_inv d with ⟨n, ms, es, Γs, Ls, ds, _, _, hΓ, hMeq, _⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hM (by simpa using hMeq)
  choose Ms Γ_rems Δ_holes hne hΓs hu htx using fun i : Fin n => ih (ds i)
  choose msx esx hdx using htx
  exact ⟨∑ i, Ms i, ∑ i, Γ_rems i, ∑ i, Δ_holes i, sum_ne_zero_of_ne_zero hn Ms hne,
    by rw [hΓ, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hΓs i,
    merge_multi_fin Ms Δ_holes hu, ⟨∑ i, msx i, ∑ i, esx i,
      ⟨(many fun i => Classical.choice (hdx i)).cast rfl rfl
        (by rw [Finset.sum_add_distrib, sum_single]) rfl (congrArg GenericType.multi hMeq.symm)⟩⟩⟩

/-- General anti-linear substitution through a weak context `W` avoiding `u.fv`. -/
theorem weakCtx_anti_linear_subst {W : WeakCtx V} {x : V} {m e : ℕ} {Γ : TypeCtx V}
    {L : LinearType} {u : Term V} (hxW : x ∉ W.capturedVars) (hdisj : Disjoint W.capturedVars u.fv)
    (d : SillyMultiDerivation m e Γ (W.plug u) (.linear L)) :
    ∃ (M_hole : MultiType) (Γ_rem Δ_hole : TypeCtx V), M_hole ≠ 0 ∧ Γ = Γ_rem + Δ_hole ∧
      Typable Δ_hole u (.multi M_hole) ∧
      Typable (Γ_rem + Finsupp.single x M_hole) (W.plug (.var x)) (.linear L) := by
  induction W generalizing m e Γ L with
  | hole =>
    simp only [WeakCtx.plug_hole] at d ⊢
    exact ⟨{L}, 0, Γ, Multiset.singleton_ne_zero L, (zero_add _).symm, ⟨m, e, ⟨mkSingleton d⟩⟩,
      ⟨0, 1, ⟨(ax x L).cast rfl rfl (zero_add _).symm rfl rfl⟩⟩⟩
  | appL W₁ v ih =>
    simp only [WeakCtx.capturedVars_appL] at hxW hdisj; simp only [WeakCtx.plug_appL] at d ⊢
    rcases app_inv d with ⟨_, _, m₂, e₂, _, Δ₁, M, dt, dv, _, _, rfl, _⟩
    rcases ih hxW hdisj dt with ⟨M_hole, Γ₁_rem, Δ_hole, hne, rfl, hu, ⟨mx, ex, ⟨dx⟩⟩⟩
    exact ⟨M_hole, Γ₁_rem + Δ₁, Δ_hole, hne, by simp [add_comm, add_left_comm], hu,
      ⟨mx + m₂ + 1, ex + e₂, ⟨(app dx dv).cast rfl rfl (by simp [add_comm, add_left_comm])
        rfl rfl⟩⟩⟩
  | appR s W₁ ih =>
    simp only [WeakCtx.capturedVars_appR] at hxW hdisj; simp only [WeakCtx.plug_appR] at d ⊢
    rcases app_inv d with ⟨m₁, e₁, _, _, Γ₁, _, M, ds, dw, _, _, rfl, _⟩
    rcases weakCtx_anti_linear_subst_many (by simp) (fun h => ih hxW hdisj h) dw with
      ⟨M_hole, Δ₁_rem, Δ_hole, hne, rfl, hu, ⟨mx, ex, ⟨dx⟩⟩⟩
    exact ⟨M_hole, Γ₁ + Δ₁_rem, Δ_hole, hne, (add_assoc _ _ _).symm, hu,
      ⟨m₁ + mx + 1, e₁ + ex, ⟨(app ds dx).cast rfl rfl (add_assoc _ _ _).symm rfl rfl⟩⟩⟩
  | esubL W₁ y v ih =>
    simp only [WeakCtx.capturedVars_esubL, Finset.mem_insert, not_or] at hxW
    rw [WeakCtx.capturedVars_esubL, Finset.disjoint_insert_left] at hdisj
    simp only [WeakCtx.plug_esubL] at d ⊢
    rcases esub_inv d with ⟨_, _, m₂, e₂, _, Δ₁, dt, dv, _, _, rfl, _⟩
    rcases ih hxW.2 hdisj.2 dt with ⟨M_hole, Γ₁_rem, Δ_hole, hne, rfl, ⟨mu, eu, ⟨du⟩⟩,
      ⟨mx, ex, ⟨dx⟩⟩⟩
    have hyΔ : y ∉ Δ_hole.support := fun hm => hdisj.1 (support_subset_fv du hm)
    have hctx_y : (Γ₁_rem + Finsupp.single x M_hole) y = (Γ₁_rem + Δ_hole) y := by
      simp [add_apply_eq_left_of_notMem hyΔ, Finsupp.single_eq_of_ne (Ne.symm hxW.1)]
    exact ⟨M_hole, Γ₁_rem.erase y + Δ₁, Δ_hole, hne,
      by rw [erase_add_of_notMem _ hyΔ]; simp [add_comm, add_left_comm], ⟨mu, eu, ⟨du⟩⟩,
      ⟨mx + m₂, ex + e₂, ⟨(esub y dx (dv.cast rfl rfl rfl rfl (by rw [hctx_y]))).cast rfl rfl
        (by rw [Finsupp.erase_add, erase_single_ne hxW.1]; simp [add_comm, add_left_comm])
        rfl rfl⟩⟩⟩
  | esubR s y W₁ ih =>
    simp only [WeakCtx.capturedVars_esubR] at hxW hdisj; simp only [WeakCtx.plug_esubR] at d ⊢
    rcases esub_inv d with ⟨m₁, e₁, _, _, Γ₁, _, ds, dw, _, _, rfl, _⟩
    rcases weakCtx_anti_linear_subst_many (by simp) (fun h => ih hxW hdisj h) dw with
      ⟨M_hole, Δ₁_rem, Δ_hole, hne, rfl, hu, ⟨mx, ex, ⟨dx⟩⟩⟩
    exact ⟨M_hole, Γ₁.erase y + Δ₁_rem, Δ_hole, hne, (add_assoc _ _ _).symm, hu,
      ⟨m₁ + mx, e₁ + ex, ⟨(esub y ds dx).cast rfl rfl (add_assoc _ _ _).symm rfl rfl⟩⟩⟩

end LinearSubst

/-! ### 5. Quantitative Subject Reduction, Correctness, Expansion, and Completeness -/

section SoundnessAndCompleteness
variable {V : Type u} [DecidableEq V] [Infinite V]

omit [Infinite V] in
private theorem many_sr_step {Rel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hsum : ∀ {n : ℕ}, 0 < n → ∀ f g : Fin n → ℕ × ℕ × ℕ,
      (∀ i, Rel (f i).1 (f i).2.1 (f i).2.2 (g i).1 (g i).2.1 (g i).2.2) →
      Rel (∑ i, (f i).1) (∑ i, (f i).2.1) (∑ i, (f i).2.2)
          (∑ i, (g i).1) (∑ i, (g i).2.1) (∑ i, (g i).2.2))
    {t t' : Term V} (ih : ∀ {m' e' : ℕ} {Γ' : TypeCtx V} {L' : LinearType}
      (d : SillyMultiDerivation m' e' Γ' t (.linear L')), ∃ (m'' e'' : ℕ)
      (d'' : SillyMultiDerivation m'' e'' Γ' t' (.linear L')), Rel m'' e'' d''.size m' e' d.size)
    {m e : ℕ} {Γ : TypeCtx V} {M : MultiType} (hM : M ≠ 0)
    (dw : SillyMultiDerivation m e Γ t (.multi M)) :
    ∃ (m' e' : ℕ) (dw' : SillyMultiDerivation m' e' Γ t' (.multi M)),
      Rel m' e' dw'.size m e dw.size := by
  classical
  rcases many_inv dw with ⟨n, ms, es, Γs, Ls, dsi, rfl, rfl, rfl, hMeq, hszw⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hM (by simpa using hMeq)
  choose ms' es' dsi' hrel using fun i : Fin n => ih (dsi i)
  let dw' : SillyMultiDerivation (∑ i, ms' i) (∑ i, es' i) (∑ i, Γs i) t' (.multi M) :=
    (many dsi').cast rfl rfl rfl rfl (congrArg GenericType.multi hMeq.symm)
  exact ⟨∑ i, ms' i, ∑ i, es' i, dw', by simpa [dw', hszw] using
    (hsum hn (fun i => (ms' i, es' i, (dsi' i).size)) (fun i => (ms i, es i, (dsi i).size))
      hrel)⟩

private theorem weakCtx_sr_lift {Rel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hadd : ∀ m' e' s' m e s a b c, Rel m' e' s' m e s →
      Rel (m' + a) (e' + b) (s' + c + 1) (m + a) (e + b) (s + c + 1) ∧
      Rel (a + m') (b + e') (c + s' + 1) (a + m) (b + e) (c + s + 1) ∧
      Rel (m' + a + 1) (e' + b) (s' + c + 1) (m + a + 1) (e + b) (s + c + 1) ∧
      Rel (a + m' + 1) (b + e') (c + s' + 1) (a + m + 1) (b + e) (c + s + 1))
    (hsum : ∀ {n : ℕ}, 0 < n → ∀ f g : Fin n → ℕ × ℕ × ℕ,
      (∀ i, Rel (f i).1 (f i).2.1 (f i).2.2 (g i).1 (g i).2.1 (g i).2.2) →
      Rel (∑ i, (f i).1) (∑ i, (f i).2.1) (∑ i, (f i).2.2)
          (∑ i, (g i).1) (∑ i, (g i).2.1) (∑ i, (g i).2.2))
    {R : Term V → Term V → Prop}
    (hroot : ∀ {r r' : Term V} {m e : ℕ} {Γ : TypeCtx V} {L : LinearType},
      R r r' → (d : SillyMultiDerivation m e Γ r (.linear L)) →
      ∃ (m' e' : ℕ) (d' : SillyMultiDerivation m' e' Γ r' (.linear L)),
        Rel m' e' d'.size m e d.size)
    {t t' : Term V} (ht : WeakClosure R t t') {m e : ℕ} {Γ : TypeCtx V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) :
    ∃ (m' e' : ℕ) (d' : SillyMultiDerivation m' e' Γ t' (.linear L)),
      Rel m' e' d'.size m e d.size := by
  rw [weakClosure_iff] at ht; rcases ht with ⟨W, r, r', hr, rfl, rfl⟩
  suffices h : ∀ (W : WeakCtx V) {m e : ℕ} {Γ : TypeCtx V} {L : LinearType}
      (d : SillyMultiDerivation m e Γ (W.plug r) (.linear L)),
      ∃ (m' e' : ℕ) (d' : SillyMultiDerivation m' e' Γ (W.plug r') (.linear L)),
        Rel m' e' d'.size m e d.size from h W d
  intro W; induction W with
  | hole => rw [WeakCtx.plug_hole, WeakCtx.plug_hole]; exact fun d => hroot hr d
  | appL _ _ ih =>
    rw [WeakCtx.plug_appL, WeakCtx.plug_appL]; intro _ _ _ _ d
    rcases app_inv d with ⟨_, _, m₂, e₂, _, _, M, dt, dv, rfl, rfl, rfl, hsz⟩
    rcases ih dt with ⟨_, _, dt', h₀⟩
    exact ⟨_, _, app dt' dv,
      by rw [size_app, hsz]; exact (hadd _ _ _ _ _ _ m₂ e₂ dv.size h₀).2.2.1⟩
  | appR _ _ ih =>
    rw [WeakCtx.plug_appR, WeakCtx.plug_appR]; intro _ _ _ _ d
    rcases app_inv d with ⟨m₁, e₁, _, _, _, _, M, ds, dw, rfl, rfl, rfl, hsz⟩
    rcases many_sr_step hsum (fun d₀ => ih d₀) (by simp) dw with ⟨_, _, dw', h₀⟩
    exact ⟨_, _, app ds dw',
      by rw [size_app, hsz]; exact (hadd _ _ _ _ _ _ m₁ e₁ ds.size h₀).2.2.2⟩
  | esubL _ y _ ih =>
    rw [WeakCtx.plug_esubL, WeakCtx.plug_esubL]; intro _ _ _ _ d
    rcases esub_inv d with ⟨_, _, m₂, e₂, _, _, dt, dv, rfl, rfl, rfl, hsz⟩
    rcases ih dt with ⟨_, _, dt', h₀⟩
    exact ⟨_, _, esub y dt' dv,
      by rw [size_esub, hsz]; exact (hadd _ _ _ _ _ _ m₂ e₂ dv.size h₀).1⟩
  | esubR _ y _ ih =>
    rw [WeakCtx.plug_esubR, WeakCtx.plug_esubR]; intro _ _ _ _ d
    rcases esub_inv d with ⟨m₁, e₁, _, _, _, _, ds, dw, rfl, rfl, rfl, hsz⟩
    rcases many_sr_step hsum (fun d₀ => ih d₀) (by simp) dw with ⟨_, _, dw', h₀⟩
    exact ⟨_, _, esub y ds dw',
      by rw [size_esub, hsz]; exact (hadd _ _ _ _ _ _ m₁ e₁ ds.size h₀).2.1⟩

private theorem rootMult_sr_aux (Lctx : SubCtx V) {x : V} {b u : Term V}
    (hdisj : Disjoint Lctx.capturedVars u.fv) {m e : ℕ} {Γ : TypeCtx V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ (.app (Lctx.plug (.lam x b)) u) (.linear L)) :
    m ≥ 1 ∧ Nonempty (SillyMultiDerivation (m - 1) e Γ (Lctx.plug (.esub b x u)) (.linear L)) := by
  induction Lctx generalizing m e Γ L with
  | hole =>
    rw [SubCtx.plug_hole] at d ⊢
    rcases app_inv d with ⟨m₁, _, m₂, _, _, _, M, dlam, du, rfl, rfl, rfl, _⟩
    rcases lam_inv dlam with ⟨_, _, _, hn, _⟩ | ⟨Γ₀, _, db, rfl, ha, _⟩
    · exact False.elim (LinearType.norm_ne_arrow M L hn.symm)
    · rcases LinearType.arrow_inj.mp ha with ⟨rfl, rfl⟩
      exact ⟨by omega, ⟨(esub x db du).cast (by omega) rfl rfl rfl rfl⟩⟩
  | esub L₁ y s ih =>
    rw [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hdisj
    rw [SubCtx.plug_esub] at d ⊢
    rcases app_inv d with ⟨_, _, mu, _, _, Δ, M, dsub, du, rfl, rfl, rfl, _⟩
    rcases esub_inv dsub with ⟨m₁, _, ms, _, _, _, dL₁, ds, rfl, rfl, rfl, _⟩
    rcases ih hdisj.2 (app dL₁ du) with ⟨_, ⟨d'⟩⟩
    have hyΔ : y ∉ Δ.support := fun hm => hdisj.1 (support_subset_fv du hm)
    exact ⟨by omega, ⟨(esub y d' (ds.cast rfl rfl rfl rfl
      (by rw [add_apply_eq_left_of_notMem hyΔ]))).cast (by omega) (by omega)
      (by rw [erase_add_of_notMem _ hyΔ]; ac_rfl) rfl rfl⟩⟩

/-- Exact quantitative subject reduction for root multiplicative steps (`m` drops by `1`). -/
theorem rootMult_subject_reduction_exact {t t' : Term V} (hstep : RootMult t t')
    {m e : ℕ} {Γ : TypeCtx V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) :
    m ≥ 1 ∧ Nonempty (SillyMultiDerivation (m - 1) e Γ t' (.linear L)) := by
  rw [rootMult_iff] at hstep
  rcases hstep with ⟨Lctx, x, b, u, hdisj, rfl, rfl⟩
  exact rootMult_sr_aux Lctx hdisj d

/-- Quantitative subject reduction for weak multiplicative steps. -/
theorem weak_subject_reduction_mult {t t' : Term V} (hstep : StepWeakMult t t')
    {m e : ℕ} {Γ : TypeCtx V} {L : LinearType} (d : SillyMultiDerivation m e Γ t (.linear L)) :
    m ≥ 1 ∧ ∃ m' < m, Nonempty (SillyMultiDerivation m' e Γ t' (.linear L)) := by
  rw [stepWeakMult_iff] at hstep
  rcases weakCtx_sr_lift (Rel := fun m' e' _ m e _ => m' < m ∧ e' = e)
    (fun _ _ _ _ _ _ _ _ _ ⟨_, _⟩ =>
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    (fun hn _ _ hfg => ⟨Finset.sum_lt_sum (fun i _ => Nat.le_of_lt (hfg i).1)
      ⟨⟨0, hn⟩, Finset.mem_univ _, (hfg _).1⟩, Finset.sum_congr rfl fun i _ => (hfg i).2⟩)
    (fun hr d₀ => by
      rcases rootMult_subject_reduction_exact hr d₀ with ⟨hm, ⟨d'⟩⟩
      exact ⟨_, _, d', by omega, rfl⟩)
    hstep d with ⟨m', _, d', hlt, rfl⟩
  exact ⟨by omega, m', hlt, ⟨d'⟩⟩

private theorem rootExp_sr {r r' : Term V} (hr : RootExp (fun _ => True) r r')
    {m e : ℕ} {Γ : TypeCtx V} {L : LinearType} (d : SillyMultiDerivation m e Γ r (.linear L)) :
    ∃ e' < e, Nonempty (SillyMultiDerivation m e' Γ r' (.linear L)) := by
  rw [rootExp_iff] at hr; rcases hr with ⟨W, x, u, _, hxW, hdisj, rfl, rfl⟩
  rw [Finset.disjoint_insert_left] at hdisj
  rcases esub_inv d with ⟨_, _, _, _, _, _, dt, du, rfl, rfl, rfl, _⟩
  rcases weakCtx_linear_subst hxW dt with ⟨M_hole, Γ_rem, hne, rfl, hsub⟩
  have hxΓ : (Γ_rem + Finsupp.single x M_hole) x + {.norm} = (Γ_rem x + {.norm}) + M_hole := by
    simp [add_comm, add_left_comm]
  rcases split_multi (du.cast rfl rfl rfl rfl (congrArg GenericType.multi hxΓ)) with
    ⟨_, e_r, _, _, _, Δ₂, rfl, rfl, rfl, ⟨du_r⟩, ⟨du_h⟩⟩
  rcases hsub hdisj.2 du_h with ⟨_, e₁', rfl, he', ⟨dt'⟩⟩
  have hxΔ₂ : x ∉ Δ₂.support := fun hm => hdisj.1 (support_subset_fv du_h hm)
  have hc : 0 < M_hole.card := Multiset.card_pos.mpr hne
  exact ⟨e₁' + e_r, by omega, ⟨(esub x dt' (du_r.cast rfl rfl rfl rfl
    (by rw [add_apply_eq_left_of_notMem hxΔ₂]))).cast (by omega) rfl
    (by rw [erase_add_of_notMem _ hxΔ₂, Finsupp.erase_add, erase_single_self, add_zero]; ac_rfl)
    rfl rfl⟩⟩

/-- Quantitative subject reduction for weak exponential steps. -/
theorem weak_subject_reduction_exp {t t' : Term V} (hstep : StepWeakExp t t')
    {m e : ℕ} {Γ : TypeCtx V} {L : LinearType} (d : SillyMultiDerivation m e Γ t (.linear L)) :
    e ≥ 1 ∧ ∃ e' < e, Nonempty (SillyMultiDerivation m e' Γ t' (.linear L)) := by
  rw [stepWeakExp_iff] at hstep
  rcases weakCtx_sr_lift (Rel := fun m' e' _ m e _ => m' = m ∧ e' < e)
    (fun _ _ _ _ _ _ _ _ _ ⟨_, _⟩ =>
      ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    (fun hn _ _ hfg => ⟨Finset.sum_congr rfl fun i _ => (hfg i).1, Finset.sum_lt_sum
      (fun i _ => Nat.le_of_lt (hfg i).2) ⟨⟨0, hn⟩, Finset.mem_univ _, (hfg _).2⟩⟩)
    (fun hr d₀ => by rcases rootExp_sr hr d₀ with ⟨e', h, ⟨d'⟩⟩; exact ⟨_, e', d', rfl, h⟩)
    hstep d with ⟨_, e', d', rfl, hlt⟩
  exact ⟨by omega, e', hlt, ⟨d'⟩⟩

private theorem subCtx_plug_gcVal_sr (Lctx : SubCtx V) {v t : Term V} (hv : v.IsValue)
    (hdisj : Disjoint Lctx.capturedVars t.fv) {m_t e_t : ℕ} {Γ_t : TypeCtx V} {T : LinearType}
    (d_t : SillyMultiDerivation m_t e_t Γ_t t (.linear T)) :
    ∀ {m_L e_L : ℕ} {Γ_L : TypeCtx V}
      (d_L : SillyMultiDerivation m_L e_L Γ_L (Lctx.plug v) (.linear .norm)),
      ∃ d' : SillyMultiDerivation (m_L + m_t) (e_L + e_t) (Γ_L + Γ_t) (Lctx.plug t) (.linear T),
        d'.size + 1 = d_L.size + d_t.size := by
  induction Lctx with
  | hole =>
    rw [SubCtx.plug_hole, SubCtx.plug_hole]; intro _ _ _ d_L
    rcases (Term.isValue_iff v).mp hv with ⟨y, b, rfl⟩
    rcases lam_inv d_L with ⟨rfl, rfl, rfl, _, hsz⟩ | ⟨_, _, _, _, ha, _⟩
    · exact ⟨d_t.cast (Nat.zero_add _).symm (Nat.zero_add _).symm (zero_add _).symm rfl rfl,
        by rw [size_cast, hsz]; omega⟩
    · exact False.elim (LinearType.arrow_ne_norm _ _ ha.symm)
  | esub L₁ z w ih =>
    rw [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hdisj
    rw [SubCtx.plug_esub, SubCtx.plug_esub]; intro _ _ _ d_L
    rcases esub_inv d_L with ⟨_, _, _, _, _, _, d₁, dw, rfl, rfl, rfl, hsz⟩
    rcases ih hdisj.2 d₁ with ⟨d₁', hsz'⟩
    have hz_t : z ∉ Γ_t.support := fun hm => hdisj.1 (support_subset_fv d_t hm)
    exact ⟨(esub z d₁' (dw.cast rfl rfl rfl rfl (by rw [add_apply_eq_left_of_notMem hz_t]))).cast
      (by omega) (by omega) (by rw [erase_add_of_notMem _ hz_t]; simp [add_comm, add_left_comm])
      rfl rfl, by simp only [size_cast, size_esub]; omega⟩

/-- Quantitative subject reduction for weak garbage-collection-by-value steps. -/
theorem weak_subject_reduction_gcVal {t t' : Term V} (hstep : StepWeakGCVal t t')
    {m e : ℕ} {Γ : TypeCtx V} {L : LinearType} (d : SillyMultiDerivation m e Γ t (.linear L)) :
    ∃ d' : SillyMultiDerivation m e Γ t' (.linear L), d'.size < d.size := by
  rw [stepWeakGCVal_iff] at hstep
  rcases weakCtx_sr_lift (Rel := fun m' e' s' m e s => m' = m ∧ e' = e ∧ s' < s)
    (fun _ _ _ _ _ _ _ _ _ ⟨_, _, _⟩ =>
      ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
       ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩)
    (fun hn _ _ hfg => ⟨Finset.sum_congr rfl fun i _ => (hfg i).1,
      Finset.sum_congr rfl fun i _ => (hfg i).2.1, Finset.sum_lt_sum
        (fun i _ => Nat.le_of_lt (hfg i).2.2) ⟨⟨0, hn⟩, Finset.mem_univ _, (hfg _).2.2⟩⟩)
    (fun hr d₀ => by
      rw [rootGCVal_iff] at hr; rcases hr with ⟨Lctx, s, v, x, hv, hxs, hdisj, rfl, rfl⟩
      rcases esub_inv d₀ with ⟨ms, es, mv, ev, Γs, _, ds, dv, rfl, rfl, rfl, hsz⟩
      have hxs' : x ∉ Γs.support := fun hm => hxs (support_subset_fv ds hm)
      have hM : Γs x + {.norm} = {.norm} := by simp [Finsupp.notMem_support_iff.mp hxs']
      let dv_cast := dv.cast rfl rfl rfl rfl (congrArg GenericType.multi hM)
      have hsz_dv : dv.size = (extractSingleton dv_cast).size := by
        rw [size_extractSingleton]; dsimp [dv_cast]; rw [size_cast]
      rcases subCtx_plug_gcVal_sr Lctx hv hdisj ds (extractSingleton dv_cast) with ⟨d', hsz'⟩
      exact ⟨mv + ms, ev + es, d'.cast (by omega) (by omega)
        (by rw [TypeCtx.erase_eq_self_of_notMem_support hxs', add_comm]) rfl rfl,
        by omega, by omega, by rw [size_cast]; omega⟩)
    hstep d with ⟨_, _, d', rfl, rfl, hlt⟩
  exact ⟨d', hlt⟩

/-- **Weak Correctness**: every typable term is strongly normalizing under `StepWeakSSC`, and
every labeled reduction sequence is bounded in multiplicative steps by `m` and exponential steps by
`e`. -/
theorem weak_correctness {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) :
    Relation.IsStronglyNormalizing StepWeakSSC t ∧
      ∀ {nt : Term V} (dseq : WeakSSCSeq t nt),
        dseq.countLabel (· = .mult) ≤ m ∧ dseq.countLabel (· = .exp) ≤ e := by
  refine ⟨?_, fun dseq => ?_⟩
  · suffices h : ∀ m e s (Γ : TypeCtx V) (t : Term V) (L : LinearType)
        (d : SillyMultiDerivation m e Γ t (.linear L)), d.size = s →
        Relation.IsStronglyNormalizing StepWeakSSC t from h m e d.size Γ t L d rfl
    intro m; induction m using Nat.strong_induction_on with | _ m ihm =>
    intro e; induction e using Nat.strong_induction_on with | _ e ihe =>
    intro s; induction s using Nat.strong_induction_on with | _ s ihs =>
    intro Γ t L d hsz
    refine Relation.isStronglyNormalizing_iff_forall_step.mpr fun t' hstep => ?_
    rw [stepWeakSSC_iff] at hstep; rcases hstep with hm | he | hg
    · rcases weak_subject_reduction_mult hm d with ⟨_, _, hm', ⟨d'⟩⟩
      exact ihm _ hm' e _ _ _ _ d' rfl
    · rcases weak_subject_reduction_exp he d with ⟨_, _, he', ⟨d'⟩⟩
      exact ihe _ he' _ _ _ _ d' rfl
    · rcases weak_subject_reduction_gcVal hg d with ⟨d', hd'⟩
      exact ihs _ (hsz ▸ hd') _ _ _ d' rfl
  · induction dseq generalizing m e Γ L with
    | nil _ => simp
    | @cons l _ _ _ hstep _ ih =>
      cases l <;> simp only [Relation.LabeledSeq.countLabel_cons, reduceCtorEq, ↓reduceIte,
          Nat.zero_add]
      · rw [stepWeakSSCLabeled_mult] at hstep
        rcases weak_subject_reduction_mult hstep d with ⟨_, _, _, ⟨d'⟩⟩
        rcases ih d' with ⟨_, _⟩; exact ⟨by omega, by assumption⟩
      · rw [stepWeakSSCLabeled_exp] at hstep
        rcases weak_subject_reduction_exp hstep d with ⟨_, _, _, ⟨d'⟩⟩
        rcases ih d' with ⟨_, _⟩; exact ⟨by assumption, by omega⟩
      · rw [stepWeakSSCLabeled_gcv] at hstep
        rcases weak_subject_reduction_gcVal hstep d with ⟨d', _⟩; exact ih d'

private theorem countLabel_ne_gcv_eq {t nt : Term V} (dseq : WeakSSCSeq t nt) :
    dseq.countLabel (· ≠ .gcv) = dseq.countLabel (· = .mult) + dseq.countLabel (· = .exp) := by
  induction dseq with
  | nil _ => simp
  | @cons l _ _ _ _ _ ih => cases l <;> simp [ih] <;> omega

/-- Non-erasing step-count bound for weak SSC reduction sequences. -/
theorem weak_correctness_non_gcv {m e : ℕ} {Γ : TypeCtx V} {t : Term V} {L : LinearType}
    (d : SillyMultiDerivation m e Γ t (.linear L)) {nt : Term V} (dseq : WeakSSCSeq t nt) :
    dseq.countLabel (· ≠ .gcv) ≤ m + e := by
  rw [countLabel_ne_gcv_eq]
  rcases (weak_correctness d).2 dseq with ⟨hm, he⟩
  omega

private abbrev NFTypable (t : Term V) (L : LinearType) : Prop :=
  ∃ (m e : ℕ) (Γ : TypeCtx V),
    Nonempty (SillyMultiDerivation m e Γ t (.linear L)) ∧ Γ.support = t.ofv

private theorem esub_nf_typable {a u : Term V} {x : V} {L : LinearType}
    (ha : NFTypable a L) (hu : NFTypable u .norm) (hx : x ∉ a.ofv) :
    NFTypable (.esub a x u) L := by
  rcases ha with ⟨ma, ea, Γa, ⟨da⟩, hsup_a⟩; rcases hu with ⟨mu, eu, Γu, ⟨du⟩, hsup_u⟩
  have hΓax : Γa x = 0 := Finsupp.notMem_support_iff.mp (hsup_a ▸ hx)
  exact ⟨ma + mu, ea + eu, Γa.erase x + Γu,
    ⟨esub x da ((mkSingleton du).cast rfl rfl rfl rfl (by simp [hΓax]))⟩,
    by simp [TypeCtx.support_add, hsup_a, hsup_u]⟩

private theorem nf_typable_aux : ∀ k (t : Term V),
    (t.size ≤ k → IsWeakAnswer t → NFTypable t .norm) ∧
    (t.size ≤ k → IsInert t → ∀ L : LinearType, NFTypable t L) := by
  intro k; induction k with
  | zero => intro t; exact ⟨fun h _ => absurd (lt_of_lt_of_le t.size_pos h) (Nat.not_lt_zero _),
    fun h _ _ => absurd (lt_of_lt_of_le t.size_pos h) (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro t; refine ⟨fun hsz ha => ?_, fun hsz hi L => ?_⟩
    · cases ha with
      | val hv =>
        rcases (Term.isValue_iff _).mp hv with ⟨x, b, rfl⟩
        exact ⟨0, 0, 0, ⟨axLam x b⟩, by simp⟩
      | @esub_inert a i _ ha hi hx =>
        simp only [Term.size_esub] at hsz
        exact esub_nf_typable ((ih a).1 (by omega) ha) ((ih i).2 (by omega) hi .norm) hx
      | @esub_ans a a' _ ha ha' _ hx =>
        simp only [Term.size_esub] at hsz
        exact esub_nf_typable ((ih a).1 (by omega) ha) ((ih a').1 (by omega) ha') hx
    · cases hi with
      | var x =>
        exact ⟨0, 1, Finsupp.single x {L}, ⟨ax x L⟩, by simp [Multiset.singleton_ne_zero]⟩
      | @app i n hi hn =>
        simp only [Term.size_app] at hsz
        rcases (ih i).2 (by omega) hi (.arrow 0 L) with ⟨mi, ei, Γi, ⟨di⟩, hsup_i⟩
        have hnn : NFTypable n .norm := match hn with
          | .ans ha => (ih n).1 (by omega) ha | .inert hi' => (ih n).2 (by omega) hi' .norm
        rcases hnn with ⟨mn, en, Γn, ⟨dn⟩, hsup_n⟩
        exact ⟨mi + mn + 1, ei + en, Γi + Γn,
          ⟨app di ((mkSingleton dn).cast rfl rfl rfl rfl (by simp))⟩,
          by simp [TypeCtx.support_add, hsup_i, hsup_n]⟩
      | @esub_inert i i' _ hi hi' hx =>
        simp only [Term.size_esub] at hsz
        exact esub_nf_typable ((ih i).2 (by omega) hi L) ((ih i').2 (by omega) hi' .norm) hx
      | @esub_ans i a _ hi ha _ hx =>
        simp only [Term.size_esub] at hsz
        exact esub_nf_typable ((ih i).2 (by omega) hi L) ((ih a).1 (by omega) ha) hx

/-- Every weak answer, inert term, and weak normal term is typable with exact shallow support. -/
theorem weak_normal_forms_typable {t : Term V} :
    (IsWeakAnswer t → ∃ (m e : ℕ) (Γ : TypeCtx V),
      Nonempty (SillyMultiDerivation m e Γ t (.linear .norm)) ∧ Γ.support = t.ofv) ∧
    (IsInert t → ∀ L : LinearType, ∃ (m e : ℕ) (Γ : TypeCtx V),
      Nonempty (SillyMultiDerivation m e Γ t (.linear L)) ∧ Γ.support = t.ofv) ∧
    (IsWeakNormal t → ∃ (m e : ℕ) (Γ : TypeCtx V),
      Nonempty (SillyMultiDerivation m e Γ t (.linear .norm)) ∧ Γ.support = t.ofv) :=
  ⟨(nf_typable_aux t.size t).1 le_rfl, (nf_typable_aux t.size t).2 le_rfl, fun hn => match hn with
    | .ans ha => (nf_typable_aux t.size t).1 le_rfl ha
    | .inert hi => (nf_typable_aux t.size t).2 le_rfl hi .norm⟩

omit [Infinite V] in
/-- Every answer admits a `(0, 0)`-derivation in the empty type context. -/
theorem isAnswer_typable_zero {a : Term V} (ha : IsAnswer a) :
    Nonempty (SillyMultiDerivation 0 0 0 a (.linear .norm)) := by
  induction ha with
  | val hv => rcases (Term.isValue_iff _).mp hv with ⟨x, b, rfl⟩; exact ⟨axLam x b⟩
  | @esub _ _ x _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩
    exact ⟨(esub x d₁ ((mkSingleton d₂).cast rfl rfl rfl rfl (by simp))).cast
      rfl rfl (by simp) rfl rfl⟩

private theorem weakCtx_se_lift {R : Term V → Term V → Prop}
    (hroot : ∀ {r r' : Term V} {Γ : TypeCtx V} {L : LinearType},
      R r r' → Typable Γ r' (.linear L) → Typable Γ r (.linear L))
    {t t' : Term V} (ht : WeakClosure R t t') {Γ : TypeCtx V} {L : LinearType}
    (h : Typable Γ t' (.linear L)) : Typable Γ t (.linear L) := by
  rcases h with ⟨_, _, ⟨d⟩⟩; rw [weakClosure_iff] at ht
  rcases ht with ⟨W, r, r', hr, rfl, rfl⟩
  rcases weakCtx_sr_lift (Rel := fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial, trivial, trivial⟩) (fun _ _ _ _ => trivial)
    (fun hr' d₀ => by
      rcases hroot hr' ⟨_, _, ⟨d₀⟩⟩ with ⟨m', e', ⟨d'⟩⟩; exact ⟨m', e', d', trivial⟩)
    (weakClosure_iff.mpr ⟨W, r', r, hr, rfl, rfl⟩) d with ⟨m', e', d', _⟩
  exact ⟨m', e', ⟨d'⟩⟩

private theorem rootMult_se (Lctx : SubCtx V) {x : V} {b u : Term V}
    (hdisj : Disjoint Lctx.capturedVars u.fv) {Γ : TypeCtx V} {L : LinearType}
    (h : Typable Γ (Lctx.plug (.esub b x u)) (.linear L)) :
    Typable Γ (.app (Lctx.plug (.lam x b)) u) (.linear L) := by
  induction Lctx generalizing Γ L with
  | hole =>
    rw [SubCtx.plug_hole] at h ⊢; rcases h with ⟨_, _, ⟨d⟩⟩
    rcases esub_inv d with ⟨m₁, e₁, m₂, e₂, _, _, db, du, _, _, rfl, _⟩
    exact ⟨m₁ + m₂ + 1, e₁ + e₂, ⟨app (lam x db) du⟩⟩
  | esub L₁ y s ih =>
    rw [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hdisj
    rw [SubCtx.plug_esub] at h ⊢; rcases h with ⟨_, _, ⟨d⟩⟩
    rcases esub_inv d with ⟨m₁, e₁, ms, es, _, _, dL₁, ds, _, _, rfl, _⟩
    rcases ih hdisj.2 ⟨m₁, e₁, ⟨dL₁⟩⟩ with ⟨_, _, ⟨d'⟩⟩
    rcases app_inv d' with ⟨ma, ea, mu, eu, _, Δu, M, dlam, du, _, _, hΓ₁, _⟩
    have hyΔu : y ∉ Δu.support := fun hm => hdisj.1 (support_subset_fv du hm)
    exact ⟨(ma + ms) + mu + 1, (ea + es) + eu, ⟨(app (esub y dlam (ds.cast rfl rfl rfl rfl
      (by rw [hΓ₁, add_apply_eq_left_of_notMem hyΔu]))) du).cast rfl rfl
      (by rw [hΓ₁, erase_add_of_notMem _ hyΔu]; simp [add_comm, add_left_comm]) rfl rfl⟩⟩

private theorem subCtx_plug_gcVal_se (Lctx : SubCtx V) {v t : Term V} {y : V} {b : Term V}
    (hv : v = .lam y b) (hdisj : Disjoint Lctx.capturedVars t.fv) :
    ∀ {m e : ℕ} {Γ : TypeCtx V} {T : LinearType},
      SillyMultiDerivation m e Γ (Lctx.plug t) (.linear T) →
      ∃ Γ_t Δ_L : TypeCtx V, Γ = Γ_t + Δ_L ∧
        Typable Γ_t t (.linear T) ∧ Typable Δ_L (Lctx.plug v) (.linear .norm) := by
  induction Lctx with
  | hole =>
    intro m e Γ T d; subst hv; rw [SubCtx.plug_hole] at d ⊢
    exact ⟨Γ, 0, (add_zero _).symm, ⟨m, e, ⟨d⟩⟩, ⟨0, 0, ⟨axLam y b⟩⟩⟩
  | esub L₁ z w ih =>
    intro _ _ _ _ d; rw [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hdisj
    rw [SubCtx.plug_esub] at d ⊢
    rcases esub_inv d with ⟨_, _, mw, ew, _, Δw, d₁, dw, _, _, rfl, _⟩
    rcases ih hdisj.2 d₁ with ⟨Γ_t, Δ_L₁, rfl, ⟨mt, et, ⟨dt⟩⟩, ⟨ml, el, ⟨dl⟩⟩⟩
    have hz_t : z ∉ Γ_t.support := fun hm => hdisj.1 (support_subset_fv dt hm)
    exact ⟨Γ_t, Δ_L₁.erase z + Δw, by rw [add_comm Γ_t Δ_L₁, erase_add_of_notMem _ hz_t,
        add_comm (Δ_L₁.erase z) Γ_t, add_assoc], ⟨mt, et, ⟨dt⟩⟩, ⟨ml + mw, el + ew, ⟨esub z dl
        (dw.cast rfl rfl rfl rfl (by rw [add_comm Γ_t Δ_L₁, add_apply_eq_left_of_notMem hz_t]))⟩⟩⟩

/-- **Weak Subject Expansion**: backward preservation of typability along `StepWeakSSC` in the exact
same context. -/
theorem weak_subject_expansion {t t' : Term V} (hstep : StepWeakSSC t t')
    {Γ : TypeCtx V} {L : LinearType} (h : Typable Γ t' (.linear L)) :
    Typable Γ t (.linear L) := by
  rw [stepWeakSSC_iff] at hstep; rcases hstep with hm | he | hg
  · rw [stepWeakMult_iff] at hm; refine weakCtx_se_lift (fun hr h' => ?_) hm h
    rw [rootMult_iff] at hr; rcases hr with ⟨Lctx, x, b, u, hdisj, rfl, rfl⟩
    exact rootMult_se Lctx hdisj h'
  · rw [stepWeakExp_iff] at he; refine weakCtx_se_lift (fun hr ⟨_, _, ⟨d'⟩⟩ => ?_) he h
    rw [rootExp_iff] at hr; rcases hr with ⟨W, x, u, _, hxW, hdisj, rfl, rfl⟩
    rw [Finset.disjoint_insert_left] at hdisj
    rcases esub_inv d' with ⟨_, _, m₂, e₂, _, Δ, dWu, du, _, _, rfl, _⟩
    rcases weakCtx_anti_linear_subst hxW hdisj.2 dWu with
      ⟨M_hole, Γ_rem, Δ_hole, _, rfl, ⟨mh, eh, ⟨dh⟩⟩, ⟨mx, ex, ⟨dx⟩⟩⟩
    have hxΔh : x ∉ Δ_hole.support := fun hm => hdisj.1 (support_subset_fv dh hm)
    have hctx_x : (Γ_rem + Finsupp.single x M_hole) x + {.norm} =
        ((Γ_rem + Δ_hole) x + {.norm}) + M_hole := by
      simp [add_apply_eq_left_of_notMem hxΔh, add_comm, add_left_comm]
    have hΓeq : (Γ_rem + Finsupp.single x M_hole).erase x + (Δ + Δ_hole) =
        (Γ_rem + Δ_hole).erase x + Δ := by
      rw [Finsupp.erase_add, erase_single_self, add_zero, erase_add_of_notMem _ hxΔh]; ac_rfl
    exact ⟨mx + (m₂ + mh), ex + (e₂ + eh), ⟨(esub x dx ((mergeMulti du dh).cast rfl rfl rfl rfl
      (congrArg GenericType.multi hctx_x.symm))).cast rfl rfl hΓeq rfl rfl⟩⟩
  · rw [stepWeakGCVal_iff] at hg; refine weakCtx_se_lift (fun hr ⟨_, _, ⟨d'⟩⟩ => ?_) hg h
    rw [rootGCVal_iff] at hr; rcases hr with ⟨Lctx, s, v, x, hv, hxs, hdisj, rfl, rfl⟩
    rcases (Term.isValue_iff v).mp hv with ⟨y, b, rfl⟩
    rcases subCtx_plug_gcVal_se Lctx rfl hdisj d' with ⟨Γs, _, rfl, ⟨ms, es, ⟨ds⟩⟩, ⟨ml, el, ⟨dl⟩⟩⟩
    have hxs' : x ∉ Γs.support := fun hm => hxs (support_subset_fv ds hm)
    have hΓsx : Γs x = 0 := Finsupp.notMem_support_iff.mp hxs'
    exact ⟨ms + ml, es + el, ⟨(esub x ds ((mkSingleton dl).cast rfl rfl rfl rfl
      (by simp [hΓsx]))).cast rfl rfl (by rw [TypeCtx.erase_eq_self_of_notMem_support hxs'])
      rfl rfl⟩⟩

/-- Subject expansion along a weak multiplicative step. -/
theorem weak_subject_expansion_mult {t t' : Term V} (hstep : StepWeakMult t t')
    {Γ : TypeCtx V} {L : LinearType} (h : Typable Γ t' (.linear L)) :
    Typable Γ t (.linear L) :=
  weak_subject_expansion (stepWeakSSC_iff.mpr (Or.inl hstep)) h

/-- Subject expansion along a weak exponential step. -/
theorem weak_subject_expansion_exp {t t' : Term V} (hstep : StepWeakExp t t')
    {Γ : TypeCtx V} {L : LinearType} (h : Typable Γ t' (.linear L)) :
    Typable Γ t (.linear L) :=
  weak_subject_expansion (stepWeakSSC_iff.mpr (Or.inr (Or.inl hstep))) h

/-- Subject expansion along a weak garbage-collection-by-value step. -/
theorem weak_subject_expansion_gcVal {t t' : Term V} (hstep : StepWeakGCVal t t')
    {Γ : TypeCtx V} {L : LinearType} (h : Typable Γ t' (.linear L)) :
    Typable Γ t (.linear L) :=
  weak_subject_expansion (stepWeakSSC_iff.mpr (Or.inr (Or.inr hstep))) h

/-- **Open Completeness**: every term reducing to a weak normal form is typable with `norm`. -/
theorem weak_completeness {t nt : Term V}
    (hred : Relation.ReflTransGen StepWeakSSC t nt) (hnf : IsWeakNormal nt) :
    ∃ Γ : TypeCtx V, Typable Γ t (.linear .norm) := by
  refine Relation.ReflTransGen.head_induction_on hred ?_ ?_
  · rcases weak_normal_forms_typable.2.2 hnf with ⟨m, e, Γ, ⟨d⟩, _⟩; exact ⟨Γ, m, e, ⟨d⟩⟩
  · intro a b hab _ ⟨Γ, hΓ⟩; exact ⟨Γ, weak_subject_expansion hab hΓ⟩

/-- **Uniform Normalization**: weak and strong normalization coincide for `StepWeakSSC`. -/
theorem weak_uniform_normalization {t : Term V} :
    Relation.IsWeaklyNormalizing StepWeakSSC t ↔ Relation.IsStronglyNormalizing StepWeakSSC t := by
  refine ⟨fun hwn => ?_, Relation.IsStronglyNormalizing.isWeaklyNormalizing⟩
  rcases Relation.isWeaklyNormalizing_iff.mp hwn with ⟨nt, hred, hnf⟩
  rcases weak_completeness hred (isNormalForm_stepWeakSSC_iff_isWeakNormal.mp hnf) with
    ⟨Γ, _, _, ⟨d⟩⟩
  exact (weak_correctness d).1

end SoundnessAndCompleteness
end SillyMultiDerivation

/-! ### 6. Non-Vacuity and Untypability Witnesses -/

section Witnesses

/-- Positive derivation, tightness, and subject-reduction witness on `V = ℕ` for
`(λ0. 0) (λ1. 1)`. -/
theorem exists_sillyMultiDerivation_witness :
    ∃ (d : SillyMultiDerivation 1 1 (0 : TypeCtx ℕ)
        (.app (.lam 0 (.var 0)) (.lam 1 (.var 1))) (.linear .norm))
      (d' : SillyMultiDerivation 0 1 (0 : TypeCtx ℕ)
        (.esub (.var 0) 0 (.lam 1 (.var 1))) (.linear .norm)),
      d.IsTight ∧ d'.IsTight ∧ 1 + 1 ≤ d.size ∧
      StepWeakMult (.app (.lam (0 : ℕ) (.var 0)) (.lam 1 (.var 1)))
        (.esub (.var 0) 0 (.lam 1 (.var 1))) := by
  let d0 := SillyMultiDerivation.ax (0 : ℕ) .norm
  let dlam : SillyMultiDerivation 0 1 (0 : TypeCtx ℕ) (.lam 0 (.var 0))
      (.linear (.arrow {.norm} .norm)) :=
    (SillyMultiDerivation.lam 0 d0).cast rfl rfl (by ext x; simp) rfl (by simp)
  let d1 := SillyMultiDerivation.axLam (1 : ℕ) (.var 1)
  let darg : SillyMultiDerivation 0 0 (0 : TypeCtx ℕ) (.lam 1 (.var 1))
      (.multi ({.norm} + {.norm})) :=
    (SillyMultiDerivation.mergeMulti (SillyMultiDerivation.mkSingleton d1)
      (SillyMultiDerivation.mkSingleton d1)).cast rfl rfl (zero_add 0) rfl rfl
  let d : SillyMultiDerivation 1 1 (0 : TypeCtx ℕ)
      (.app (.lam 0 (.var 0)) (.lam 1 (.var 1))) (.linear .norm) :=
    (SillyMultiDerivation.app dlam darg).cast rfl rfl (zero_add 0) rfl rfl
  let d' : SillyMultiDerivation 0 1 (0 : TypeCtx ℕ)
      (.esub (.var 0) 0 (.lam 1 (.var 1))) (.linear .norm) :=
    (SillyMultiDerivation.esub 0 d0 (darg.cast rfl rfl rfl rfl (by simp))).cast
      rfl rfl (by ext x; simp) rfl rfl
  exact ⟨d, d', by simp, by simp, SillyMultiDerivation.size_ge_add d, stepWeakMult_iff.mpr
    (WeakClosure.of_root (rootMult_iff.mpr ⟨.hole, 0, .var 0, .lam 1 (.var 1), by simp⟩))⟩

/-- Strict relevance separation witness `t.ofv ⊂ Γ.support ⊂ t.fv` on `V = ℕ`. -/
theorem exists_strict_relevance_witness :
    ∃ (m e : ℕ) (Γ : TypeCtx ℕ) (t : Term ℕ) (L : LinearType),
      Nonempty (SillyMultiDerivation m e Γ t (.linear L)) ∧
      t.ofv ⊂ Γ.support ∧ Γ.support ⊂ t.fv := by
  let t : Term ℕ := .app (.lam 0 (.app (.var 1) (.lam 3 (.var 4)))) (.var 2)
  let dlam : SillyMultiDerivation 1 1 (Finsupp.single (1 : ℕ) {.arrow 0 .norm})
      (.lam 0 (.app (.var 1) (.lam 3 (.var 4)))) (.linear (.arrow 0 .norm)) :=
    (SillyMultiDerivation.lam 0 ((SillyMultiDerivation.app
      (SillyMultiDerivation.ax (1 : ℕ) (.arrow 0 .norm))
      ((SillyMultiDerivation.mkSingleton (SillyMultiDerivation.axLam (3 : ℕ) (.var 4))).cast
        rfl rfl rfl rfl (by simp))).cast
      rfl rfl (add_zero _) rfl rfl)).cast rfl rfl (erase_single_ne (by decide) _) rfl (by simp)
  let Γ : TypeCtx ℕ := Finsupp.single 1 {.arrow 0 .norm} + Finsupp.single 2 {.norm}
  have hofv : t.ofv = {2} := by simp [t]
  have hsup : Γ.support = {1, 2} := by
    ext x; simp only [Γ, TypeCtx.support_add, Finset.mem_union, Finsupp.mem_support_iff,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;> simp [h1, h2, Ne.symm]
  have hfv : t.fv = {1, 2, 4} := by
    ext x; simp only [t, Term.fv_app, Term.fv_lam, Term.fv_var, Finset.mem_union,
      Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert]; omega
  exact ⟨1 + 0 + 1, 1 + 1, Γ, t, .norm, ⟨SillyMultiDerivation.app dlam
    ((SillyMultiDerivation.mkSingleton (SillyMultiDerivation.ax (2 : ℕ) .norm)).cast
      rfl rfl rfl rfl (by simp))⟩,
    by rw [hofv, hsup]; decide, by rw [hsup, hfv]; decide⟩

private theorem not_delta_arrow_and_multi : ∀ (k : ℕ) (M : MultiType) (L : LinearType),
    (LinearType.arrow M L).depth ≤ k →
    ¬ (Typable (0 : TypeCtx ℕ) (.lam 0 (.app (.var 0) (.var 0))) (.linear (.arrow M L)) ∧
       Typable (0 : TypeCtx ℕ) (.lam 0 (.app (.var 0) (.var 0))) (.multi M)) := by
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
  intro M L hdep ⟨⟨_, _, ⟨dlam⟩⟩, ⟨_, _, ⟨dm⟩⟩⟩
  rcases SillyMultiDerivation.lam_inv dlam with ⟨_, _, _, hn, _⟩ | ⟨_, _, dapp, _, ha, _⟩
  · exact LinearType.arrow_ne_norm M L hn
  · rcases LinearType.arrow_inj.mp ha with ⟨hMeq, rfl⟩
    rcases SillyMultiDerivation.app_inv dapp with ⟨_, _, _, _, _, _, M', dx₁, dx₂, _, _, rfl, _⟩
    rcases SillyMultiDerivation.ax_inv dx₁ with ⟨_, _, rfl, _⟩
    rcases SillyMultiDerivation.many_inv dx₂ with ⟨n, _, _, Γs, Ls, dxi, _, _, rfl, hM', _⟩
    have hΓ2 : (∑ i : Fin n, Γs i) 0 = M' + {.norm} := by
      rw [hM', fin_sum_apply]; exact Finset.sum_congr rfl fun i _ => by
        rw [(SillyMultiDerivation.ax_inv (dxi i)).2.2.1, Finsupp.single_eq_same]
    have hM_eq : M = {.arrow M' L} + (M' + {.norm}) := by
      rw [hMeq, Finsupp.add_apply, Finsupp.single_eq_same, hΓ2]
    have hM_mem : LinearType.arrow M' L ∈ M := by
      rw [hM_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
    rcases SillyMultiDerivation.split_multi (hM_eq ▸ dm) with ⟨_, _, Γ_hd, _, _, _, _, _, h0,
      ⟨d_hd⟩, _⟩
    have hM'_add : M = M' + ({.arrow M' L} + {.norm}) := by rw [hM_eq]; ac_rfl
    rcases SillyMultiDerivation.split_multi (hM'_add ▸ dm) with ⟨_, _, Γ_m', _, _, _, _, _, h0',
      ⟨dm'⟩, _⟩
    exact ih _ (lt_of_lt_of_le (LinearType.depth_lt_arrow_left hM_mem) hdep) M' L le_rfl
      ⟨⟨_, _, ⟨(SillyMultiDerivation.extractSingleton d_hd).cast rfl rfl
        (TypeCtx.add_eq_zero_iff.mp h0.symm).1 rfl rfl⟩⟩,
       ⟨_, _, ⟨dm'.cast rfl rfl (TypeCtx.add_eq_zero_iff.mp h0'.symm).1 rfl rfl⟩⟩⟩

/-- Negative untypability witness on `V = ℕ`: self-application `(λ0. 0 0) (λ0. 0 0)` is
untypable under any context and linear type. -/
theorem not_typable_omega (Γ : TypeCtx ℕ) (L : LinearType) :
    ¬ Typable Γ (.app (.lam 0 (.app (.var 0) (.var 0)))
      (.lam 0 (.app (.var 0) (.var 0)))) (.linear L) := by
  rintro ⟨_, _, ⟨d⟩⟩; have hΓ0 : Γ = 0 := SillyMultiDerivation.eq_zero_of_isClosed d (by simp)
  subst hΓ0; rcases SillyMultiDerivation.app_inv d with ⟨_, _, _, _, _, _, M, d₁, d₂, _, _, _, _⟩
  rcases SillyMultiDerivation.split_multi d₂ with ⟨_, _, _, _, _, _, _, _, _, ⟨d₂'⟩, _⟩
  exact not_delta_arrow_and_multi (LinearType.arrow M L).depth M L le_rfl
    ⟨⟨_, _, ⟨d₁.cast rfl rfl (SillyMultiDerivation.eq_zero_of_isClosed d₁ (by simp)) rfl rfl⟩⟩,
     ⟨_, _, ⟨d₂'.cast rfl rfl (SillyMultiDerivation.eq_zero_of_isClosed d₂' (by simp)) rfl rfl⟩⟩⟩

end Witnesses
end MultiTypes
