module

public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Basic
public import PaperLib.Order.Lattice.ResiduatedTriangularNorm
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Basic.Logic.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Subtype
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Lattice
import Mathlib.Order.SetNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE

/-!
# Left-Continuous & Continuous Triangular Norms, Residua, MV-Algebras, and Chang's Theory

Developed under standard Lean axioms across three parts (companion blueprint):
1. Left-continuous & jointly continuous triangular norms (`IsLeftContinuousTNorm`,
   `PaperLib.ContinuousTNorm`), Galois adjunction equivalence with `TNorm.IsResiduated`,
   uniqueness of residua, prelinearity via `TNorm.IsResiduated.resid_max_resid`, divisibility via
   `TNorm.min_eq_mul_resid`, closed forms for `lukasiewicz`, `godel`, `product`, and negative
   witnesses for `drastic` via `TNorm.not_isResiduated_drastic`.
2. Chang's MV-algebras (`_root_.MVAlgebra`), standard `[0, 1]` bridge to
   `PaperLib.ContinuousTNorm.lukasiewicz` directly on `MVAlgebra.instMVAlgebraIcc (1 : ℝ)`,
   order/lattice laws, quotient MV-algebras `(MVAlgebra.idealOrderIsoPseudoMVIdeal A I).Quotient`
   equipped with commutative `_root_.MVAlgebra` via `PseudoMVAlgebra.toMVAlgebraOfAddComm`,
   prime quotient chain characterization on `@PseudoMVAlgebra.IsPseudoMVChain`, prime ideal
   separation via `PseudoMVIdeal.exists_isPrime_le_and_notMem`, Chang's Subdirect Representation
   via `MVAlgebra.isRepresentablePseudoMV` and `PseudoMVAlgebra.primeNormalQuotientPi`, and
   chain witnesses on `Bool` (via `BooleanAlgebra.toMVAlgebra`), `unitInterval`, and `Bool × Bool`.
3. Wajsberg's Łukasiewicz propositional calculus (`LukasiewiczFormula`, `LukasiewiczProv`),
   soundness, `LindenbaumMV`, and Chang completeness equivalence `lukasiewiczProv_tfae`.

## Main definitions

- `PaperLib.Logic.GodelFuzzyQE.IsLeftContinuousTNorm`,
  `PaperLib.Logic.GodelFuzzyQE.mvIdealQuotientMVAlgebra`,
  `PaperLib.Logic.GodelFuzzyQE.LukasiewiczFormula`,
  `PaperLib.Logic.GodelFuzzyQE.LukasiewiczProv`,
  `PaperLib.Logic.GodelFuzzyQE.LindenbaumMV`.

## Main results

- `PaperLib.Logic.GodelFuzzyQE.isLeftContinuousTNorm_iff_isResiduated`,
  `PaperLib.Logic.GodelFuzzyQE.residuum_unique`,
  `PaperLib.Logic.GodelFuzzyQE.ContinuousTNorm.isLeftContinuous`,
  `PaperLib.Logic.GodelFuzzyQE.not_isLeftContinuous_drastic`,
  `PaperLib.Logic.GodelFuzzyQE.not_continuous_drastic`.
- `PaperLib.Logic.GodelFuzzyQE.mvAlgebra_changSubdirect_linearChains`,
  `PaperLib.Logic.GodelFuzzyQE.lukasiewiczProv_sound`,
  `PaperLib.Logic.GodelFuzzyQE.lukasiewiczProv_tfae`.

## References

- C. C. Chang, *Algebraic analysis of many valued logics*, Trans. Amer. Math. Soc. **88**
  (1958), 467–490, `doi:10.1090/s0002-9947-1958-0094302-9`.
- C. C. Chang, *A new proof of the completeness of the Lukasiewicz axioms*, Trans. Amer. Math.
  Soc. **93** (1959), 74–80, `doi:10.2307/1993423`.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic **8**, Kluwer,
  2000, `doi:10.1007/978-94-015-9540-7`.
- F. Esteva and L. Godo, *Monoidal t-norm based logic—towards a logic for left-continuous
  t-norms*, Fuzzy Sets and Systems **124** (2001), 271–288,
  `doi:10.1016/s0165-0114(01)00098-7`.
-/

public section

universe u v w

namespace PaperLib.Logic.GodelFuzzyQE

section TNormResiduum

/-! ### Part 1: Left-Continuous & Continuous Triangular Norms and Residua -/

/-- A triangular norm `T` on `[0, 1]` is left-continuous if it preserves arbitrary suprema in its
first argument (equivalently in both arguments by commutativity). -/
@[expose]
def IsLeftContinuousTNorm (T : TNorm) : Prop :=
  ∀ (y : unitInterval) (S : Set unitInterval),
    T (sSup S) y = sSup ((fun x ↦ T x y) '' S)

/-- Definitional unfolding of `IsLeftContinuousTNorm`. -/
theorem isLeftContinuousTNorm_def (T : TNorm) :
    IsLeftContinuousTNorm T =
      ∀ (y : unitInterval) (S : Set unitInterval),
        T (sSup S) y = sSup ((fun x ↦ T x y) '' S) := rfl

/-- Equivalence characterization of `IsLeftContinuousTNorm`. -/
@[grind =]
theorem isLeftContinuousTNorm_iff {T : TNorm} :
    IsLeftContinuousTNorm T ↔
      ∀ (y : unitInterval) (S : Set unitInterval),
        T (sSup S) y = sSup ((fun x ↦ T x y) '' S) := Iff.rfl

/-- Symmetry of left-continuity in the second argument. -/
theorem IsLeftContinuousTNorm.sSup_right {T : TNorm} (hT : IsLeftContinuousTNorm T)
    (x : unitInterval) (S : Set unitInterval) :
    T x (sSup S) = sSup ((fun y ↦ T x y) '' S) := by
  simpa only [T.comm x] using hT x S

private lemma resid_eq_sSup (T : TNorm) (x y : unitInterval) :
    T.resid x y = sSup {z : unitInterval | T z x ≤ y} := by
  refine le_antisymm ?_ (sSup_le fun z hz ↦ T.le_resid_of_mul_le hz)
  rw [← Subtype.coe_le_coe, T.coe_resid]
  refine csSup_le (T.residSet_nonempty x y) ?_
  rintro r ⟨z, hz, rfl⟩
  exact le_sSup (α := unitInterval) hz

/-- Characterization: a triangular norm `T` on `[0, 1]` is left-continuous iff it is
residuated (`T.IsResiduated`). -/
theorem isLeftContinuousTNorm_iff_isResiduated (T : TNorm) :
    IsLeftContinuousTNorm T ↔ T.IsResiduated := by
  refine ⟨fun hT ↦ TNorm.isResiduated_iff_resid_mul_le.mpr fun x y ↦ ?_,
    fun hres y S ↦ le_antisymm ?_ (sSup_le ?_)⟩
  · rw [resid_eq_sSup T x y, hT x {z : unitInterval | T z x ≤ y}]
    exact sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  · set u : unitInterval := sSup ((fun x ↦ T x y) '' S)
    rw [← hres y u (sSup S)]
    refine sSup_le fun x hx ↦ ?_
    rw [hres y u x]
    exact le_sSup ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact T.mono (le_sSup hx) le_rfl

/-- Converse of the residuated adjunction: any t-norm admitting an adjoint implication `J`
satisfies `IsLeftContinuousTNorm`. -/
theorem isLeftContinuousTNorm_of_exists_residuum (T : TNorm)
    (hres : ∃ J : unitInterval → unitInterval → unitInterval,
      ∀ x y z, T x z ≤ y ↔ z ≤ J x y) :
    IsLeftContinuousTNorm T := by
  obtain ⟨J, hJ⟩ := hres
  intro y S
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [T.comm, hJ y _ (sSup S)]
    refine sSup_le fun x hx ↦ ?_
    rw [← hJ, T.comm]
    exact le_sSup ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact T.mono (le_sSup hx) le_rfl

/-- **Uniqueness of the Residuum**: any binary operation `J` satisfying the Galois adjunction
with `T` equals `T.resid` pointwise. -/
theorem residuum_unique (T : TNorm) {J : unitInterval → unitInterval → unitInterval}
    (hJ : ∀ x y z, T x z ≤ y ↔ z ≤ J x y) : J = T.resid := by
  have hres : T.IsResiduated :=
    (isLeftContinuousTNorm_iff_isResiduated T).mp
      (isLeftContinuousTNorm_of_exists_residuum T ⟨J, hJ⟩)
  funext x y
  refine le_antisymm ?_ ?_
  · rw [hres x y (J x y), T.comm (J x y) x]
    exact (hJ x y (J x y)).mpr le_rfl
  · rw [← hJ x y (T.resid x y), T.comm x (T.resid x y)]
    exact hres.resid_mul_le x y

/-- Every jointly continuous triangular norm on `[0, 1]` is left-continuous. -/
theorem ContinuousTNorm.isLeftContinuous (T : PaperLib.ContinuousTNorm) :
    IsLeftContinuousTNorm T.toTNorm :=
  (isLeftContinuousTNorm_iff_isResiduated T.toTNorm).mpr
    (TNorm.isResiduated_of_continuous T.toTNorm T.continuous)

/-- Left-continuity guarantees the residuated bound `T x (T.resid x y) ≤ y`. -/
theorem IsLeftContinuousTNorm.tNorm_residuum_le {T : TNorm} (hT : IsLeftContinuousTNorm T)
    (x y : unitInterval) : T x (T.resid x y) ≤ y :=
  ((isLeftContinuousTNorm_iff_isResiduated T).mp hT).mul_resid_le x y

/-- **Residuated Galois Adjunction**: `T x z ≤ y ↔ z ≤ T.resid x y`. -/
theorem tNorm_le_iff_le_residuum {T : TNorm} (hT : IsLeftContinuousTNorm T)
    (x y z : unitInterval) : T x z ≤ y ↔ z ≤ T.resid x y := by
  rw [T.comm x z]
  exact (((isLeftContinuousTNorm_iff_isResiduated T).mp hT) x y z).symm

/-- Characterization: a t-norm is left-continuous iff `T.resid` satisfies the Galois adjunction. -/
theorem isLeftContinuousTNorm_iff_adjunction (T : TNorm) :
    IsLeftContinuousTNorm T ↔ ∀ x y z, T x z ≤ y ↔ z ≤ T.resid x y :=
  ⟨fun hT ↦ tNorm_le_iff_le_residuum hT,
    fun hadj ↦ isLeftContinuousTNorm_of_exists_residuum T ⟨T.resid, hadj⟩⟩

/-- For a left-continuous t-norm `T`, `T.resid x y = 1 ↔ x ≤ y`. -/
theorem residuum_eq_one_iff {T : TNorm} (hT : IsLeftContinuousTNorm T)
    {x y : unitInterval} : T.resid x y = 1 ↔ x ≤ y :=
  ((isLeftContinuousTNorm_iff_isResiduated T).mp hT).le_iff_resid_eq_one.symm

/-- Left unit law for the residuum: `T.resid 1 y = y`. -/
theorem residuum_one_left {T : TNorm} (hT : IsLeftContinuousTNorm T) (y : unitInterval) :
    T.resid 1 y = y :=
  ((isLeftContinuousTNorm_iff_isResiduated T).mp hT).one_resid y

/-- Reflexivity of the residuum: `T.resid x x = 1`. -/
theorem residuum_self {T : TNorm} (hT : IsLeftContinuousTNorm T) (x : unitInterval) :
    T.resid x x = 1 :=
  ((isLeftContinuousTNorm_iff_isResiduated T).mp hT).resid_self x

/-- Antitonicity of `T.resid x y` in the antecedent `x`. -/
theorem residuum_antitone_left {T : TNorm} (hT : IsLeftContinuousTNorm T)
    {x₁ x₂ : unitInterval} (hx : x₁ ≤ x₂) (y : unitInterval) :
    T.resid x₂ y ≤ T.resid x₁ y :=
  (tNorm_le_iff_le_residuum hT x₁ y _).mp
    (le_trans (T.mono hx le_rfl) (hT.tNorm_residuum_le x₂ y))

/-- Monotonicity of `T.resid x y` in the consequent `y`. -/
theorem residuum_mono_right {T : TNorm} (hT : IsLeftContinuousTNorm T)
    (x : unitInterval) {y₁ y₂ : unitInterval} (hy : y₁ ≤ y₂) :
    T.resid x y₁ ≤ T.resid x y₂ :=
  (tNorm_le_iff_le_residuum hT x y₂ _).mp (le_trans (hT.tNorm_residuum_le x y₁) hy)

/-- **Prelinearity** for any left-continuous t-norm `T`: `max (T.resid x y) (T.resid y x) = 1`
(reusing `TNorm.IsResiduated.resid_max_resid`). -/
theorem residuum_prelinearity {T : TNorm} (hT : IsLeftContinuousTNorm T)
    (x y : unitInterval) : max (T.resid x y) (T.resid y x) = 1 :=
  ((isLeftContinuousTNorm_iff_isResiduated T).mp hT).resid_max_resid x y

/-- **Divisibility** for every jointly continuous t-norm `T`:
`T x (T.toTNorm.resid x y) = min x y` (reusing `TNorm.min_eq_mul_resid`). -/
theorem continuousTNorm_divisible (T : PaperLib.ContinuousTNorm) (x y : unitInterval) :
    T x (T.toTNorm.resid x y) = min x y :=
  (TNorm.min_eq_mul_resid T.toTNorm T.continuous x y).symm

/-! #### Exact Closed-Form Residua and Drastic Counterexample -/

/-- Exact closed-form residuum of `PaperLib.ContinuousTNorm.lukasiewicz`:
$R_{T_{\mathrm{L}}}(x, y) = \min(1, 1 - x + y)$. -/
theorem coe_residuum_lukasiewicz (x y : unitInterval) :
    (TNorm.resid PaperLib.ContinuousTNorm.lukasiewicz.toTNorm x y : ℝ) =
      min 1 (1 - (x : ℝ) + (y : ℝ)) := by
  let J : unitInterval → unitInterval → unitInterval := fun a b ↦
    ⟨min 1 (1 - (a : ℝ) + (b : ℝ)),
      le_min zero_le_one (by linarith [a.2.2, b.2.1]), min_le_left 1 _⟩
  have hadj : ∀ a b z : unitInterval,
      PaperLib.ContinuousTNorm.lukasiewicz.toTNorm a z ≤ b ↔ z ≤ J a b := by
    intro a b z
    rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe,
      PaperLib.ContinuousTNorm.toTNorm_lukasiewicz, TNorm.coe_lukasiewicz]
    change max 0 ((a : ℝ) + (z : ℝ) - 1) ≤ (b : ℝ) ↔
      (z : ℝ) ≤ min 1 (1 - (a : ℝ) + (b : ℝ))
    simp only [max_le_iff, le_min_iff]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨z.2.2, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨b.2.1, by linarith⟩⟩
  exact congrArg Subtype.val (congrFun (congrFun (residuum_unique _ hadj) x) y).symm

/-- Exact closed-form residuum of `PaperLib.ContinuousTNorm.godel`:
$R_{T_{\mathrm{G}}}(x, y) = 1$ if $x \le y$ and $y$ otherwise. -/
theorem residuum_godel (x y : unitInterval) :
    TNorm.resid PaperLib.ContinuousTNorm.godel.toTNorm x y = if x ≤ y then 1 else y := by
  let J : unitInterval → unitInterval → unitInterval := fun a b ↦ if a ≤ b then 1 else b
  have hadj : ∀ a b z : unitInterval,
      PaperLib.ContinuousTNorm.godel.toTNorm a z ≤ b ↔ z ≤ J a b := by
    intro a b z
    rw [PaperLib.ContinuousTNorm.toTNorm_godel, TNorm.godel_apply]
    dsimp only [J]
    split_ifs with hab
    · exact ⟨fun _ ↦ unitInterval.le_one', fun _ ↦ (min_le_left a z).trans hab⟩
    · simp only [min_le_iff]
      exact ⟨fun h ↦ h.elim (fun ha ↦ absurd ha hab) id, fun hz ↦ Or.inr hz⟩
  exact (congrFun (congrFun (residuum_unique _ hadj) x) y).symm

/-- Exact closed-form residuum of `PaperLib.ContinuousTNorm.product` on `[0, 1]`:
$R_{T_{\mathrm{P}}}(x, y) = 1$ if $x \le y$ and $y / x$ otherwise. -/
theorem coe_residuum_product (x y : unitInterval) :
    (TNorm.resid PaperLib.ContinuousTNorm.product.toTNorm x y : ℝ) =
      if x ≤ y then 1 else (y : ℝ) / (x : ℝ) := by
  let J : unitInterval → unitInterval → unitInterval := fun a b ↦
    if h : a ≤ b then 1 else
      ⟨(b : ℝ) / (a : ℝ), by positivity [b.2.1, a.2.1],
        div_le_one_of_le₀ (le_of_not_ge h) a.2.1⟩
  have hadj : ∀ a b z : unitInterval,
      PaperLib.ContinuousTNorm.product.toTNorm a z ≤ b ↔ z ≤ J a b := by
    intro a b z
    rw [PaperLib.ContinuousTNorm.toTNorm_product]
    dsimp only [J]
    split_ifs with hab
    · refine ⟨fun _ ↦ unitInterval.le_one', fun _ ↦ ?_⟩
      rw [← Subtype.coe_le_coe, TNorm.coe_product]
      exact (mul_le_mul_of_nonneg_left z.2.2 a.2.1).trans (by rw [mul_one]; exact hab)
    · have ha_pos : 0 < (a : ℝ) := lt_of_le_of_lt b.2.1 (lt_of_not_ge hab)
      rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, TNorm.coe_product]
      change (a : ℝ) * (z : ℝ) ≤ (b : ℝ) ↔ (z : ℝ) ≤ (b : ℝ) / (a : ℝ)
      rw [le_div_iff₀ ha_pos, mul_comm]
  have hcoe := congrArg Subtype.val (congrFun (congrFun (residuum_unique _ hadj) x) y).symm
  dsimp only [J] at hcoe
  rw [hcoe]
  split_ifs <;> rfl

/-- Negative witness: the drastic t-norm `TNorm.drastic` fails `IsLeftContinuousTNorm`
(reusing `TNorm.not_isResiduated_drastic`). -/
theorem not_isLeftContinuous_drastic : ¬ IsLeftContinuousTNorm TNorm.drastic :=
  fun h ↦ TNorm.not_isResiduated_drastic ((isLeftContinuousTNorm_iff_isResiduated _).mp h)

/-- Negative witness: the drastic t-norm `TNorm.drastic` fails joint continuity on `[0, 1]^2`
(reusing `TNorm.not_isResiduated_drastic`). -/
theorem not_continuous_drastic :
    ¬ Continuous (fun p : unitInterval × unitInterval ↦ TNorm.drastic p.1 p.2) :=
  fun hc ↦ TNorm.not_isResiduated_drastic (TNorm.isResiduated_of_continuous TNorm.drastic hc)

end TNormResiduum

/-! ### Part 2: Chang's MV-Algebras, Unit Interval Bridge, Ideals, and Subdirect Representation -/

section MVAlgebraCore

open _root_.MVAlgebra

/-- Scoped non-negativity witness `0 ≤ (1 : ℝ)` enabling `MVAlgebra.instMVAlgebraIcc (1 : ℝ)` on
`unitInterval` (`Set.Icc (0 : ℝ) 1`). -/
scoped instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Bridge theorem: Łukasiewicz strong conjunction in `MVAlgebra.instMVAlgebraIcc (1 : ℝ)` on
`unitInterval` equals `PaperLib.ContinuousTNorm.lukasiewicz`. -/
theorem unitInterval_mvMul_eq_lukasiewicz (x y : unitInterval) :
    @mvMul unitInterval (instMVAlgebraIcc (1 : ℝ)) x y =
      PaperLib.ContinuousTNorm.lukasiewicz x y := by
  apply Subtype.ext
  rw [coe_mvMul_icc, PaperLib.ContinuousTNorm.coe_lukasiewicz]
  change ((x : ℝ) + (y : ℝ) - 1) ⊔ 0 = max 0 ((x : ℝ) + (y : ℝ) - 1)
  rw [sup_comm]

/-- Bridge theorem: Wajsberg implication in `MVAlgebra.instMVAlgebraIcc (1 : ℝ)` on `unitInterval`
equals the residuum of `PaperLib.ContinuousTNorm.lukasiewicz`. -/
theorem unitInterval_mvImp_eq_residuum (x y : unitInterval) :
    @mvImp unitInterval (instMVAlgebraIcc (1 : ℝ)) x y =
      TNorm.resid PaperLib.ContinuousTNorm.lukasiewicz.toTNorm x y := by
  apply Subtype.ext
  rw [mvImp_def, coe_mvAdd_icc, coe_mvNeg_icc, coe_residuum_lukasiewicz]
  change (1 - (x : ℝ) + (y : ℝ)) ⊓ 1 = min 1 (1 - (x : ℝ) + (y : ℝ))
  rw [inf_comm]

/-- Bridge theorem: natural MV-order in `MVAlgebra.instMVAlgebraIcc (1 : ℝ)` on `unitInterval`
coincides with `≤`. -/
theorem unitInterval_mvLe_iff (x y : unitInterval) :
    @mvLe unitInterval (instMVAlgebraIcc (1 : ℝ)) x y ↔ x ≤ y :=
  mvLe_icc_iff

/-- Bridge theorem: derived join in `MVAlgebra.instMVAlgebraIcc (1 : ℝ)` on `unitInterval`
coincides with `max`. -/
theorem unitInterval_mvSup_eq_max (x y : unitInterval) :
    @mvSup unitInterval (instMVAlgebraIcc (1 : ℝ)) x y = max x y :=
  Subtype.ext (coe_mvSup_icc x y)

/-- Bridge theorem: derived meet in `MVAlgebra.instMVAlgebraIcc (1 : ℝ)` on `unitInterval`
coincides with `min`. -/
theorem unitInterval_mvInf_eq_min (x y : unitInterval) :
    @mvInf unitInterval (instMVAlgebraIcc (1 : ℝ)) x y = min x y :=
  Subtype.ext (coe_mvInf_icc x y)

section AlgebraLaws

variable {A : Type u} [_root_.MVAlgebra A]

private lemma mvLe_mvAdd_left_aux (x y : A) : mvLe x (mvAdd x y) := by
  have h := mvAdd_mono (mvLe_refl x) (zero_mvLe y)
  rwa [mvAdd_zero] at h

private lemma mvLe_mvAdd_right_aux (x y : A) : mvLe y (mvAdd x y) := by
  rw [mvAdd_comm]; exact mvLe_mvAdd_left_aux y x

private lemma mvSub_le_self_aux (x y : A) : mvLe (mvSub x y) x := by
  rw [mvSub_def, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp, mvImp_def, mvNeg_neg]
  exact mvLe_mvAdd_right_aux y x

/-- Residuation of truncated subtraction: `x ≤ y ⊕ z ↔ x ⊖ z ≤ y`. -/
theorem mvSub_adj (x y z : A) : mvLe x (mvAdd y z) ↔ mvLe (mvSub x z) y := by
  rw [mvAdd_comm y z, mvSub_def, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp, mvImp_def, mvNeg_neg]

/-- Left distributivity of `mvAdd` over `mvInf`: `x ⊕ (y ∧ z) = (x ⊕ y) ∧ (x ⊕ z)`. -/
theorem mvAdd_mvInf_left (x y z : A) :
    mvAdd x (mvInf y z) = mvInf (mvAdd x y) (mvAdd x z) := by
  refine mvLe_antisymm (le_mvInf
    (mvAdd_mono (mvLe_refl x) (mvInf_le_left y z))
    (mvAdd_mono (mvLe_refl x) (mvInf_le_right y z))) ?_
  have h1 : mvLe (mvSub (mvInf (mvAdd x y) (mvAdd x z)) x) (mvInf y z) := by
    rw [le_mvInf_iff, ← mvSub_adj, ← mvSub_adj, mvAdd_comm y x, mvAdd_comm z x]
    exact ⟨mvInf_le_left _ _, mvInf_le_right _ _⟩
  rw [mvAdd_comm x (mvInf y z)]
  exact (mvSub_adj _ (mvInf y z) x).mpr h1

/-- Right distributivity of `mvAdd` over `mvInf`: `(x ∧ y) ⊕ z = (x ⊕ z) ∧ (y ⊕ z)`. -/
theorem mvInf_mvAdd_right (x y z : A) :
    mvAdd (mvInf x y) z = mvInf (mvAdd x z) (mvAdd y z) := by
  rw [mvAdd_comm, mvAdd_mvInf_left, mvAdd_comm z x, mvAdd_comm z y]

/-- Subadditivity of meet with respect to truncated sum: `(a ⊕ c) ∧ b ≤ (a ∧ b) ⊕ (c ∧ b)`. -/
theorem mvInf_mvAdd_le (a b c : A) :
    mvLe (mvInf (mvAdd a c) b) (mvAdd (mvInf a b) (mvInf c b)) := by
  let lhs := mvInf (mvAdd a c) b
  have h1 : mvLe lhs (mvAdd (mvInf a b) c) :=
    (mvSub_adj lhs (mvInf a b) c).mpr (le_mvInf
      ((mvSub_adj lhs a c).mp (mvInf_le_left _ _))
      (mvLe_trans (mvSub_le_self_aux lhs c) (mvInf_le_right _ _)))
  have hsub_c : mvLe (mvSub lhs (mvInf a b)) c := by
    rw [← mvSub_adj, mvAdd_comm]; exact h1
  have hsub_b : mvLe (mvSub lhs (mvInf a b)) b :=
    mvLe_trans (mvSub_le_self_aux lhs _) (mvInf_le_right _ _)
  rw [mvAdd_comm (mvInf a b)]
  exact (mvSub_adj lhs (mvInf c b) (mvInf a b)).mpr (le_mvInf hsub_c hsub_b)

private lemma mvNeg_mvSup_aux (u v : A) :
    mvNeg (mvSup u v) = mvInf (mvNeg u) (mvNeg v) := by
  rw [mvInf_def, mvNeg_neg, mvNeg_neg]

private lemma mvNeg_mvInf_aux (u v : A) :
    mvNeg (mvInf u v) = mvSup (mvNeg u) (mvNeg v) := by
  rw [mvInf_def, mvNeg_neg]

private lemma mvMul_mvInf_left_aux (a b c : A) :
    mvMul a (mvInf b c) = mvInf (mvMul a b) (mvMul a c) := by
  let d := mvInf (mvMul a b) (mvMul a c)
  have hmul_l : ∀ p q : A, mvLe (mvMul p q) p := fun p q ↦ by
    simpa only [mvMul_one] using mvMul_mono (mvLe_refl p) (mvLe_one q)
  have had : mvInf a d = d :=
    mvLe_antisymm (mvInf_le_right a d)
      (le_mvInf (mvLe_trans (mvInf_le_left _ _) (hmul_l a b)) (mvLe_refl d))
  have haux : ∀ p q : A, mvAdd (mvNeg p) (mvMul p q) = mvSup (mvNeg p) q := fun p q ↦ by
    rw [mvSup_comm, mvSup_def, mvAdd_comm (mvNeg q) (mvNeg p), ← mvMul_def, mvAdd_comm]
  have hstep : mvAdd (mvNeg a) d = mvSup (mvNeg a) (mvInf b c) := by
    rw [mvAdd_mvInf_left, haux, haux, ← mvSup_mvInf_left]
  calc mvMul a (mvInf b c)
      = mvSup mvZero (mvMul a (mvInf b c)) := (mvSup_eq_right_of_mvLe (zero_mvLe _)).symm
    _ = mvMul a (mvSup (mvNeg a) (mvInf b c)) := by rw [mvMul_mvSup, ← mvSub_def, mvSub_self]
    _ = mvMul a (mvAdd (mvNeg a) d) := by rw [← hstep]
    _ = d := by rw [← mvImp_def, ← mvInf_eq_mvMul_mvImp, had]

private lemma mvAdd_mvSup_right_aux (u v w : A) :
    mvAdd (mvSup u v) w = mvSup (mvAdd u w) (mvAdd v w) := by
  have hmul : ∀ a b : A, mvAdd a b = mvNeg (mvMul (mvNeg a) (mvNeg b)) := fun a b ↦ by
    rw [mvMul_def, mvNeg_neg, mvNeg_neg, mvNeg_neg]
  calc mvAdd (mvSup u v) w
      = mvNeg (mvMul (mvInf (mvNeg u) (mvNeg v)) (mvNeg w)) := by rw [hmul, mvNeg_mvSup_aux]
    _ = mvSup (mvAdd u w) (mvAdd v w) := by
        rw [mvMul_comm, mvMul_mvInf_left_aux, mvMul_comm (mvNeg w), mvMul_comm (mvNeg w),
          mvNeg_mvInf_aux, ← hmul u w, ← hmul v w]

/-- Chang's **prelinearity** identity in any MV-algebra: `(x →_W y) ∨ (y →_W x) = 1`. -/
theorem mvSup_mvImp_symm (x y : A) : mvSup (mvImp x y) (mvImp y x) = mvOne := by
  let m := mvInf x y
  have hm : (mvOne : A) = mvSup (mvImp x m) (mvImp y m) := by
    calc (mvOne : A)
        = mvImp m m := (mvImp_self m).symm
      _ = mvAdd (mvNeg (mvInf x y)) m := by rw [mvImp_def]
      _ = mvSup (mvImp x m) (mvImp y m) := by
          rw [mvInf_def, mvNeg_neg, mvAdd_mvSup_right_aux, ← mvImp_def, ← mvImp_def]
  have hle₁ : mvLe (mvImp x m) (mvImp x y) := by
    rw [mvImp_def, mvImp_def]; exact mvAdd_mono (mvLe_refl _) (mvInf_le_right x y)
  have hle₂ : mvLe (mvImp y m) (mvImp y x) := by
    rw [mvImp_def, mvImp_def]; exact mvAdd_mono (mvLe_refl _) (mvInf_le_left x y)
  refine mvLe_antisymm (mvLe_one _) ?_
  rw [hm]
  exact mvSup_le (mvLe_trans hle₁ (mvLe_mvSup_left _ _)) (mvLe_trans hle₂ (mvLe_mvSup_right _ _))

/-- Orthogonality of symmetric truncated differences: `(x ⊖ y) ∧ (y ⊖ x) = 0`. -/
@[simp]
theorem mvInf_mvSub_symm (x y : A) : mvInf (mvSub x y) (mvSub y x) = mvZero := by
  have h := congrArg mvNeg (mvSup_mvImp_symm x y)
  have hneg_imp : ∀ a b : A, mvNeg (mvImp a b) = mvSub a b := fun a b ↦ by
    rw [mvImp_def, mvSub_def, mvMul_def, mvNeg_neg]
  rwa [mvNeg_mvSup_aux, hneg_imp, hneg_imp, mvNeg_one] at h

end AlgebraLaws

/-! ### Part 2B: Canonical `MVAlgebra.Ideal`, Quotients, Prime Separation, and Chang's Theorem -/

section ChangRepresentation

/-- Characterization of `@PseudoMVAlgebra.IsPseudoMVChain C (MVAlgebra.toPseudoMVAlgebra C)`
in terms of `Nontrivial C` and totality of `MVAlgebra.mvLe`. -/
theorem isPseudoMVChain_toPseudoMVAlgebra_iff {C : Type u} [_root_.MVAlgebra C] :
    @PseudoMVAlgebra.IsPseudoMVChain C (MVAlgebra.toPseudoMVAlgebra C) ↔
      Nontrivial C ∧ ∀ x y : C, MVAlgebra.mvLe x y ∨ MVAlgebra.mvLe y x := by
  let _ : PseudoMVAlgebra C := MVAlgebra.toPseudoMVAlgebra C
  exact PseudoMVAlgebra.isPseudoMVChain_iff_nontrivial_and_le_total

/-- Equivalent characterization of `@PseudoMVAlgebra.IsPseudoMVChain C
(MVAlgebra.toPseudoMVAlgebra C)` in terms of `(MVAlgebra.mvOne : C) ≠ MVAlgebra.mvZero` and
totality of `MVAlgebra.mvLe`. -/
theorem isPseudoMVChain_toPseudoMVAlgebra_iff_mvOne_ne_mvZero {C : Type u}
    [_root_.MVAlgebra C] :
    @PseudoMVAlgebra.IsPseudoMVChain C (MVAlgebra.toPseudoMVAlgebra C) ↔
      (MVAlgebra.mvOne : C) ≠ MVAlgebra.mvZero ∧
        ∀ x y : C, MVAlgebra.mvLe x y ∨ MVAlgebra.mvLe y x := by
  let _ : PseudoMVAlgebra C := MVAlgebra.toPseudoMVAlgebra C
  exact PseudoMVAlgebra.isPseudoMVChain_iff

/-- Bridge between `@PseudoMVAlgebra.IsPseudoMVChain` under `PseudoMVAlgebra.toMVAlgebraOfAddComm`
and the underlying `PseudoMVAlgebra.IsPseudoMVChain M`. -/
theorem isPseudoMVChain_toMVAlgebraOfAddComm_iff {M : Type u} [PseudoMVAlgebra M]
    (hcomm : ∀ x y : M, x + y = y + x) :
    @PseudoMVAlgebra.IsPseudoMVChain M
        (@MVAlgebra.toPseudoMVAlgebra M (PseudoMVAlgebra.toMVAlgebraOfAddComm M hcomm)) ↔
      PseudoMVAlgebra.IsPseudoMVChain M := by
  let instMV : _root_.MVAlgebra M := PseudoMVAlgebra.toMVAlgebraOfAddComm M hcomm
  rw [@isPseudoMVChain_toPseudoMVAlgebra_iff_mvOne_ne_mvZero M instMV,
    PseudoMVAlgebra.isPseudoMVChain_iff]
  have hone : @MVAlgebra.mvOne M instMV = (1 : M) := PseudoMVAlgebra.pNegL_zero
  have hzero : @MVAlgebra.mvZero M instMV = (0 : M) := rfl
  have hle : ∀ x y : M, @MVAlgebra.mvLe M instMV x y ↔ x ≤ y := fun x y ↦ by
    change pNegL x + y = @MVAlgebra.mvOne M instMV ↔ x ≤ y
    rw [hone, PseudoMVAlgebra.le_iff_pNegL_add_eq_one]
  rw [hone, hzero]
  simp only [hle]

/-- Scoped `PseudoMVIdeal.IsNormalClass` instance for the image of any `MVAlgebra.Ideal A`
under `MVAlgebra.idealOrderIsoPseudoMVIdeal A`. -/
scoped instance instIsNormalClassIdealOrderIso {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A) :
    @PseudoMVIdeal.IsNormalClass A (MVAlgebra.toPseudoMVAlgebra A)
      (MVAlgebra.idealOrderIsoPseudoMVIdeal A I) :=
  @PseudoMVIdeal.IsNormalClass.mk A (MVAlgebra.toPseudoMVAlgebra A)
    (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)
    (MVAlgebra.isNormal_idealOrderIsoPseudoMVIdeal _)

/-- Scoped `PseudoMVAlgebra` instance on the canonical quotient
`(MVAlgebra.idealOrderIsoPseudoMVIdeal A I).Quotient`. -/
scoped instance instPseudoMVAlgebraIdealOrderIsoQuotient {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A) :
    PseudoMVAlgebra (@PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A)
      (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)) :=
  @PseudoMVIdeal.instPseudoMVAlgebraQuotient A (MVAlgebra.toPseudoMVAlgebra A)
    (MVAlgebra.idealOrderIsoPseudoMVIdeal A I) (instIsNormalClassIdealOrderIso I)

/-- Addition on the quotient `(MVAlgebra.idealOrderIsoPseudoMVIdeal A I).Quotient` is commutative
for every `I : MVAlgebra.Ideal A`. -/
theorem mvIdealQuotient_add_comm {A : Type u} [_root_.MVAlgebra A] (I : MVAlgebra.Ideal A)
    (q₁ q₂ : @PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A)
      (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)) :
    q₁ + q₂ = q₂ + q₁ := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  induction q₁ using PseudoMVIdeal.quotient_induction_on with | _ x =>
  induction q₂ using PseudoMVIdeal.quotient_induction_on with | _ y =>
  change (MVAlgebra.idealOrderIsoPseudoMVIdeal A I).quotientMk (MVAlgebra.mvAdd x y) =
    (MVAlgebra.idealOrderIsoPseudoMVIdeal A I).quotientMk (MVAlgebra.mvAdd y x)
  rw [MVAlgebra.mvAdd_comm]

/-- Commutative `_root_.MVAlgebra` structure on the canonical quotient
`(MVAlgebra.idealOrderIsoPseudoMVIdeal A I).Quotient`, obtained via
`PseudoMVAlgebra.toMVAlgebraOfAddComm`. -/
@[expose, instance_reducible]
def mvIdealQuotientMVAlgebra {A : Type u} [_root_.MVAlgebra A] (I : MVAlgebra.Ideal A) :
    _root_.MVAlgebra (@PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A)
      (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)) :=
  PseudoMVAlgebra.toMVAlgebraOfAddComm _ (mvIdealQuotient_add_comm I)

/-- Definitional unfolding of `mvIdealQuotientMVAlgebra`. -/
theorem mvIdealQuotientMVAlgebra_def {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A) :
    mvIdealQuotientMVAlgebra I =
      PseudoMVAlgebra.toMVAlgebraOfAddComm _ (mvIdealQuotient_add_comm I) := rfl

/-- Zero in `mvIdealQuotientMVAlgebra I` is the quotient zero class. -/
theorem mvIdealQuotientMVAlgebra_mvZero {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A) :
    @MVAlgebra.mvZero _ (mvIdealQuotientMVAlgebra I) =
      @PseudoMVIdeal.quotientMk A (MVAlgebra.toPseudoMVAlgebra A)
        (MVAlgebra.idealOrderIsoPseudoMVIdeal A I) MVAlgebra.mvZero := rfl

/-- Negation in `mvIdealQuotientMVAlgebra I` agrees with quotient `pNegL`. -/
theorem mvIdealQuotientMVAlgebra_mvNeg {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A)
    (q : @PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A)
      (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)) :
    @MVAlgebra.mvNeg _ (mvIdealQuotientMVAlgebra I) q = PseudoMVAlgebra.pNegL q := rfl

/-- Addition in `mvIdealQuotientMVAlgebra I` agrees with quotient `+`. -/
theorem mvIdealQuotientMVAlgebra_mvAdd {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A)
    (q₁ q₂ : @PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A)
      (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)) :
    @MVAlgebra.mvAdd _ (mvIdealQuotientMVAlgebra I) q₁ q₂ = q₁ + q₂ := rfl

/-- Nontriviality of `(MVAlgebra.idealOrderIsoPseudoMVIdeal A I).Quotient` is equivalent to
properness `I.IsProper`. -/
theorem nontrivial_mvIdealQuotient_iff_isProper {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A) :
    Nontrivial (@PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A)
      (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)) ↔ I.IsProper := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  exact (PseudoMVIdeal.nontrivial_quotient_iff_isProper
    (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)).trans
    (MVAlgebra.isProper_idealOrderIsoPseudoMVIdeal_iff I)

/-- **Prime Quotient Theorem**: for `I : MVAlgebra.Ideal A`, the quotient
`(MVAlgebra.idealOrderIsoPseudoMVIdeal A I).Quotient` (equipped with its commutative MV-algebra
structure via `PseudoMVAlgebra.toMVAlgebraOfAddComm`) is an MV-chain iff `I.IsPrime`. -/
theorem isPseudoMVChain_mvQuotient_iff_isPrime {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A) :
    @PseudoMVAlgebra.IsPseudoMVChain
        (@PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A)
          (MVAlgebra.idealOrderIsoPseudoMVIdeal A I))
        (@MVAlgebra.toPseudoMVAlgebra _ (mvIdealQuotientMVAlgebra I)) ↔
      I.IsPrime := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rw [mvIdealQuotientMVAlgebra_def, isPseudoMVChain_toMVAlgebraOfAddComm_iff]
  exact (PseudoMVIdeal.isPseudoMVChain_quotient_iff_isPrime
    (MVAlgebra.idealOrderIsoPseudoMVIdeal A I)).trans
    (MVAlgebra.isPrime_idealOrderIsoPseudoMVIdeal_iff I)

/-- **Ideal Separation Theorem**: for every `I : MVAlgebra.Ideal A` and `a ∉ I`, there exists a
prime MV-ideal `P : MVAlgebra.Ideal A` with `I ≤ P` and `a ∉ P` (reusing
`PseudoMVIdeal.exists_isPrime_le_and_notMem`). -/
theorem exists_isPrime_ideal_le_and_notMem {A : Type u} [_root_.MVAlgebra A]
    (I : MVAlgebra.Ideal A) {a : A} (ha : a ∉ I) :
    ∃ P : MVAlgebra.Ideal A, P.IsPrime ∧ I ≤ P ∧ a ∉ P := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let e := MVAlgebra.idealOrderIsoPseudoMVIdeal A
  have ha' : a ∉ e I := by rwa [MVAlgebra.mem_idealOrderIsoPseudoMVIdeal]
  obtain ⟨Q, hQprime, hIQ, haQ⟩ := PseudoMVIdeal.exists_isPrime_le_and_notMem (e I) ha'
  refine ⟨e.symm Q, ?_, ?_, ?_⟩
  · rw [← MVAlgebra.isPrime_idealOrderIsoPseudoMVIdeal_iff, e.apply_symm_apply]
    exact hQprime
  · exact e.le_iff_le.mp (by simpa only [e.apply_symm_apply] using hIQ)
  · rwa [MVAlgebra.mem_idealOrderIsoPseudoMVIdeal_symm]

/-- **Chang's Prime Ideal Separation Theorem**: for every nonzero element `a ≠ 0` of an
MV-algebra `A`, there exists a prime MV-ideal `P : MVAlgebra.Ideal A` with `a ∉ P`. -/
theorem exists_isPrime_ideal_notMem {A : Type u} [_root_.MVAlgebra A]
    {a : A} (ha : a ≠ MVAlgebra.mvZero) :
    ∃ P : MVAlgebra.Ideal A, P.IsPrime ∧ a ∉ P := by
  have hbot : a ∉ (⊥ : MVAlgebra.Ideal A) := by rwa [MVAlgebra.Ideal.mem_bot]
  obtain ⟨P, hPprime, _, haP⟩ := exists_isPrime_ideal_le_and_notMem (⊥ : MVAlgebra.Ideal A) hbot
  exact ⟨P, hPprime, haP⟩

/-- The intersection of all prime MV-ideals of `A` is `⊥ = {0}` (reusing
`PseudoMVIdeal.sInf_isPrime_eq_bot`). -/
theorem sInf_isPrime_ideal_eq_bot (A : Type u) [_root_.MVAlgebra A] :
    sInf {P : MVAlgebra.Ideal A | P.IsPrime} = (⊥ : MVAlgebra.Ideal A) := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [MVAlgebra.Ideal.mem_bot]
    by_contra hx0
    obtain ⟨P, hPprime, hxP⟩ := exists_isPrime_ideal_notMem hx0
    exact hxP (MVAlgebra.Ideal.mem_sInf.mp hx P hPprime)
  · rw [MVAlgebra.Ideal.mem_bot.mp hx]
    exact (sInf {P : MVAlgebra.Ideal A | P.IsPrime}).mvZero_mem

/-- Injectivity of the canonical subdirect product evaluation
`PseudoMVAlgebra.primeNormalQuotientPi A` on any `_root_.MVAlgebra A` (reusing
`MVAlgebra.isRepresentablePseudoMV` and `PseudoMVAlgebra.isRepresentablePseudoMV_tfae`). -/
theorem injective_primeNormalQuotientPi (A : Type u) [_root_.MVAlgebra A] :
    @Function.Injective A
      (∀ P : @Subtype (@PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A))
        (fun P ↦ @PseudoMVIdeal.IsPrime A (MVAlgebra.toPseudoMVAlgebra A) P ∧
          @PseudoMVIdeal.IsNormal A (MVAlgebra.toPseudoMVAlgebra A) P),
        @PseudoMVIdeal.Quotient A (MVAlgebra.toPseudoMVAlgebra A) P.1)
      (@PseudoMVAlgebra.primeNormalQuotientPi A (MVAlgebra.toPseudoMVAlgebra A)) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  exact ((PseudoMVAlgebra.isRepresentablePseudoMV_tfae A).out 1 2).mp
    (MVAlgebra.isRepresentablePseudoMV A)

/-- **Chang's Subdirect Representation Theorem** (1959):
Every MV-algebra `A : Type u` embeds as a subdirect product of a family of linearly ordered
MV-chains `C i : Type u` (injective homomorphism preserving `0`, `¬`, `⊕`, with every coordinate
projection surjective), derived directly from `MVAlgebra.isRepresentablePseudoMV` and
`PseudoMVAlgebra.primeNormalQuotientPi`. -/
theorem mvAlgebra_changSubdirect_linearChains (A : Type u) [_root_.MVAlgebra A] :
    ∃ (ι : Type u) (C : ι → Type u) (_ : ∀ i, _root_.MVAlgebra (C i)),
      (∀ i, @PseudoMVAlgebra.IsPseudoMVChain (C i) (MVAlgebra.toPseudoMVAlgebra (C i))) ∧
      ∃ Φ : A → (∀ i, C i),
        Function.Injective Φ ∧
        (∀ i, Function.Surjective (fun a ↦ Φ a i)) ∧
        (∀ i, Φ MVAlgebra.mvZero i = MVAlgebra.mvZero) ∧
        (∀ a i, Φ (MVAlgebra.mvNeg a) i = MVAlgebra.mvNeg (Φ a i)) ∧
        (∀ a b i, Φ (MVAlgebra.mvAdd a b) i = MVAlgebra.mvAdd (Φ a i) (Φ b i)) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let ι : Type u := {P : PseudoMVIdeal A // P.IsPrime ∧ P.IsNormal}
  have hcomm : ∀ (P : ι) (q₁ q₂ : P.1.Quotient), q₁ + q₂ = q₂ + q₁ := by
    intro P q₁ q₂
    induction q₁ using PseudoMVIdeal.quotient_induction_on with | _ x =>
    induction q₂ using PseudoMVIdeal.quotient_induction_on with | _ y =>
    change P.1.quotientMk (MVAlgebra.mvAdd x y) = P.1.quotientMk (MVAlgebra.mvAdd y x)
    rw [MVAlgebra.mvAdd_comm]
  let instC : ∀ P : ι, _root_.MVAlgebra P.1.Quotient :=
    fun P ↦ PseudoMVAlgebra.toMVAlgebraOfAddComm P.1.Quotient (hcomm P)
  refine ⟨ι, fun P ↦ P.1.Quotient, instC, fun P ↦ ?_,
    fun a P ↦ PseudoMVAlgebra.primeNormalQuotientPi A a P,
    injective_primeNormalQuotientPi A, fun P ↦ ?_, fun P ↦ ?_, fun a P ↦ ?_, fun a b P ↦ ?_⟩
  · exact (isPseudoMVChain_toMVAlgebraOfAddComm_iff (hcomm P)).mpr
      (PseudoMVAlgebra.isPseudoMVChain_primeNormalQuotient P)
  · exact P.1.quotientMkHom_surjective
  · exact P.1.quotientMk_zero
  · dsimp only
    rw [PseudoMVAlgebra.primeNormalQuotientPi_apply, ← MVAlgebra.pNegL_toPseudoMVAlgebra,
      P.1.quotientMk_pNegL]
    rfl
  · exact P.1.quotientMk_add a b

end ChangRepresentation

section ChainWitnesses

/-- Positive witness: the two-element Boolean MV-algebra `Bool` (via `BooleanAlgebra.toMVAlgebra`)
is a linearly ordered MV-chain. -/
theorem isPseudoMVChain_bool :
    @PseudoMVAlgebra.IsPseudoMVChain Bool
      (@MVAlgebra.toPseudoMVAlgebra Bool (BooleanAlgebra.toMVAlgebra Bool)) := by
  let _ : _root_.MVAlgebra Bool := BooleanAlgebra.toMVAlgebra Bool
  rw [isPseudoMVChain_toPseudoMVAlgebra_iff]
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Positive witness: `unitInterval` with `MVAlgebra.instMVAlgebraIcc (1 : ℝ)` is a linearly
ordered MV-chain. -/
theorem isPseudoMVChain_unitInterval :
    @PseudoMVAlgebra.IsPseudoMVChain unitInterval
      (@MVAlgebra.toPseudoMVAlgebra unitInterval (MVAlgebra.instMVAlgebraIcc (1 : ℝ))) := by
  let _ : _root_.MVAlgebra unitInterval := MVAlgebra.instMVAlgebraIcc (1 : ℝ)
  rw [isPseudoMVChain_toPseudoMVAlgebra_iff]
  refine ⟨⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩, fun x y ↦ ?_⟩
  simpa only [unitInterval_mvLe_iff] using le_total x y

/-- Negative witness: `Bool × Bool` with product Boolean MV-algebra operations
(`BooleanAlgebra.toMVAlgebra (Bool × Bool)`) is not an MV-chain. -/
theorem not_isPseudoMVChain_prod_bool :
    ¬ @PseudoMVAlgebra.IsPseudoMVChain (Bool × Bool)
        (@MVAlgebra.toPseudoMVAlgebra (Bool × Bool)
          (BooleanAlgebra.toMVAlgebra (Bool × Bool))) := by
  let _ : _root_.MVAlgebra (Bool × Bool) := BooleanAlgebra.toMVAlgebra (Bool × Bool)
  intro hchain
  rw [isPseudoMVChain_toPseudoMVAlgebra_iff] at hchain
  rcases hchain.2 (true, false) (false, true) with h | h
  · rw [MVAlgebra.mvLe_def, MVAlgebra.mvOne_def] at h
    exact Bool.false_ne_true (congrArg Prod.fst h)
  · rw [MVAlgebra.mvLe_def, MVAlgebra.mvOne_def] at h
    exact Bool.false_ne_true (congrArg Prod.snd h)

end ChainWitnesses

end MVAlgebraCore

/-! ### Part 3: Łukasiewicz Propositional Logic, Lindenbaum Algebra, Soundness & Completeness -/

section LukasiewiczLogic

open _root_.MVAlgebra

/-- Syntax of infinite-valued Łukasiewicz propositional formulas over propositional variables `P`,
with falsum `bot` and Wajsberg implication `imp`. -/
inductive LukasiewiczFormula (P : Type u) : Type u
  | var : P → LukasiewiczFormula P
  | bot : LukasiewiczFormula P
  | imp : LukasiewiczFormula P → LukasiewiczFormula P → LukasiewiczFormula P
  deriving DecidableEq

namespace LukasiewiczFormula

/-- Negation abbreviation `¬φ := φ → ⊥`. -/
@[expose]
def neg {P : Type u} (φ : LukasiewiczFormula P) : LukasiewiczFormula P := imp φ bot

/-- Unfolding of `neg`. -/
theorem neg_def {P : Type u} (φ : LukasiewiczFormula P) : neg φ = imp φ bot := rfl

/-- Strong disjunction `φ ⊕ ψ := ¬φ → ψ`. -/
@[expose]
def add {P : Type u} (φ ψ : LukasiewiczFormula P) : LukasiewiczFormula P := imp (neg φ) ψ

/-- Unfolding of `add`. -/
theorem add_def {P : Type u} (φ ψ : LukasiewiczFormula P) : add φ ψ = imp (neg φ) ψ := rfl

/-- Algebraic evaluation of a Łukasiewicz formula in any MV-algebra `A` under valuation
`v : P → A`. -/
@[expose]
def evalMV {P : Type u} {A : Type v} [_root_.MVAlgebra A] (v : P → A) :
    LukasiewiczFormula P → A
  | var p => v p
  | bot => mvZero
  | imp φ ψ => mvImp (evalMV v φ) (evalMV v ψ)

/-- Evaluation of a propositional variable. -/
@[simp, grind =] theorem evalMV_var {P : Type u} {A : Type v} [_root_.MVAlgebra A]
    (v : P → A) (p : P) : evalMV v (.var p) = v p := rfl

/-- Evaluation of falsum `⊥`. -/
@[simp, grind =] theorem evalMV_bot {P : Type u} {A : Type v} [_root_.MVAlgebra A]
    (v : P → A) : evalMV v (.bot : LukasiewiczFormula P) = mvZero := rfl

/-- Evaluation of implication `φ → ψ`. -/
@[simp, grind =] theorem evalMV_imp {P : Type u} {A : Type v} [_root_.MVAlgebra A] (v : P → A)
    (φ ψ : LukasiewiczFormula P) :
    evalMV v (.imp φ ψ) = mvImp (evalMV v φ) (evalMV v ψ) := rfl

/-- Evaluation of negation `¬φ`. -/
@[simp, grind =] theorem evalMV_neg {P : Type u} {A : Type v} [_root_.MVAlgebra A] (v : P → A)
    (φ : LukasiewiczFormula P) : evalMV v (neg φ) = mvNeg (evalMV v φ) := by
  simp only [neg, evalMV_imp, evalMV_bot, mvImp_zero]

/-- Evaluation of strong disjunction `φ ⊕ ψ`. -/
@[simp, grind =] theorem evalMV_add {P : Type u} {A : Type v} [_root_.MVAlgebra A] (v : P → A)
    (φ ψ : LukasiewiczFormula P) : evalMV v (add φ ψ) = mvAdd (evalMV v φ) (evalMV v ψ) := by
  simp only [add, evalMV_imp, evalMV_neg, mvImp_def, mvNeg_neg]

end LukasiewiczFormula

/-- Hilbert-style derivability `LukasiewiczProv φ` (`⊢_L φ`) for Łukasiewicz infinite-valued
propositional logic via Wajsberg's four axiom schemas (L1)–(L4) and Modus Ponens. -/
inductive LukasiewiczProv {P : Type u} : LukasiewiczFormula P → Prop
  | ax1 (φ ψ : LukasiewiczFormula P) :
      LukasiewiczProv (.imp φ (.imp ψ φ))
  | ax2 (φ ψ χ : LukasiewiczFormula P) :
      LukasiewiczProv (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ)))
  | ax3 (φ ψ : LukasiewiczFormula P) :
      LukasiewiczProv (.imp (.imp (.imp φ ψ) ψ) (.imp (.imp ψ φ) φ))
  | ax4 (φ ψ : LukasiewiczFormula P) :
      LukasiewiczProv (.imp (.imp (.neg φ) (.neg ψ)) (.imp ψ φ))
  | mp {φ ψ : LukasiewiczFormula P} :
      LukasiewiczProv (.imp φ ψ) → LukasiewiczProv φ → LukasiewiczProv ψ

/-- Every MV-homomorphism commutes with `LukasiewiczFormula.evalMV`. -/
theorem mvHom_map_evalMV {P : Type u} {A : Type v} {B : Type w}
    [_root_.MVAlgebra A] [_root_.MVAlgebra B]
    (f : MVHom A B) (v : P → A) (φ : LukasiewiczFormula P) :
    f (LukasiewiczFormula.evalMV v φ) = LukasiewiczFormula.evalMV (f ∘ v) φ := by
  induction φ with
  | var _ => rfl
  | bot => exact f.map_mvZero
  | imp φ ψ ih₁ ih₂ =>
    rw [LukasiewiczFormula.evalMV_imp, f.map_mvImp, ih₁, ih₂, LukasiewiczFormula.evalMV_imp]

private lemma mvImp_trans_ax {A : Type v} [_root_.MVAlgebra A] (a b c : A) :
    mvLe (mvImp a b) (mvImp (mvImp b c) (mvImp a c)) := by
  have h1 : mvLe (mvSub a c) (mvAdd (mvSub a b) (mvSub b c)) := by
    let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    have htri := PseudoMVIdeal.pSubL_triangle a b c
    rw [PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pSubL_def,
      MVAlgebra.pMul_toPseudoMVAlgebra, MVAlgebra.pMul_toPseudoMVAlgebra,
      MVAlgebra.pMul_toPseudoMVAlgebra] at htri
    exact htri
  have hneg_imp : ∀ x y : A, mvNeg (mvSub x y) = mvImp x y := fun x y ↦ by
    rw [mvSub_def, mvMul_def, mvNeg_neg, mvNeg_neg, ← mvImp_def]
  have hadj : mvLe (mvMul (mvImp b c) (mvImp a b)) (mvImp a c) := by
    rw [← mvNeg_mvLe_mvNeg_iff]
    have hmul : mvNeg (mvMul (mvImp b c) (mvImp a b)) = mvAdd (mvSub a b) (mvSub b c) := by
      rw [mvMul_def, mvNeg_neg, mvAdd_comm, ← hneg_imp a b, ← hneg_imp b c,
        mvNeg_neg, mvNeg_neg]
    rw [hmul, ← hneg_imp a c, mvNeg_neg]
    exact h1
  exact mvLe_mvMul_iff_mvLe_mvImp.mp hadj

/-- **Algebraic Soundness** of Łukasiewicz propositional logic: every derivable formula evaluates
to `mvOne` in every MV-algebra under every valuation. -/
theorem lukasiewiczProv_sound {P : Type u} {φ : LukasiewiczFormula P} (h : LukasiewiczProv φ)
    {A : Type v} [_root_.MVAlgebra A] (v : P → A) : LukasiewiczFormula.evalMV v φ = mvOne := by
  induction h with
  | ax1 φ ψ =>
    simp only [LukasiewiczFormula.evalMV_imp]
    rw [← mvLe_iff_mvImp_eq_one, mvImp_def]
    exact mvLe_mvAdd_right_aux _ _
  | ax2 φ ψ χ =>
    simp only [LukasiewiczFormula.evalMV_imp]
    rw [← mvLe_iff_mvImp_eq_one]
    exact mvImp_trans_ax _ _ _
  | ax3 φ ψ =>
    simp only [LukasiewiczFormula.evalMV_imp]
    rw [← mvLe_iff_mvImp_eq_one]
    simp only [mvImp_def, ← mvSup_def]
    rw [mvSup_comm]
    exact mvLe_refl _
  | ax4 φ ψ =>
    simp only [LukasiewiczFormula.evalMV_imp, LukasiewiczFormula.evalMV_neg]
    rw [← mvLe_iff_mvImp_eq_one, mvImp_def, mvNeg_neg,
      mvAdd_comm (LukasiewiczFormula.evalMV v _), ← mvImp_def]
    exact mvLe_refl _
  | mp _ _ ih1 ih2 =>
    simp only [LukasiewiczFormula.evalMV_imp] at ih1
    rwa [ih2, one_mvImp] at ih1

/-- Soundness specialized to the canonical `[0, 1]` MV-algebra
`MVAlgebra.instMVAlgebraIcc (1 : ℝ)`. -/
theorem lukasiewiczProv_sound_unitInterval {P : Type u} {φ : LukasiewiczFormula P}
    (h : LukasiewiczProv φ) (v : P → unitInterval) :
    @LukasiewiczFormula.evalMV P unitInterval (instMVAlgebraIcc (1 : ℝ)) v φ = 1 := by
  have hs := @lukasiewiczProv_sound P φ h unitInterval (instMVAlgebraIcc (1 : ℝ)) v
  apply Subtype.ext
  rw [hs]
  exact coe_mvOne_icc

section LindenbaumAlgebra

open LukasiewiczProv (ax1 ax2 ax3 ax4 mp)

/-- Positive syntactic witness: `⊢_L φ → φ`. -/
theorem lukasiewiczProv_imp_self {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp φ φ) := by
  let a : LukasiewiczFormula P := .imp φ (.imp φ φ)
  have h1 : LukasiewiczProv a := ax1 φ φ
  have h3 : LukasiewiczProv (.imp (.imp φ a) a) := mp (ax1 a (.imp φ a)) h1
  have h4 : LukasiewiczProv (.imp (.imp a φ) φ) := mp (ax3 φ a) h3
  exact mp (mp (ax2 φ (.imp a φ) φ) (ax1 φ a)) h4

private lemma luk_assert {P : Type u} (φ ψ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp φ (.imp (.imp φ ψ) ψ)) :=
  mp (mp (ax2 φ (.imp (.imp ψ φ) φ) (.imp (.imp φ ψ) ψ)) (ax1 φ (.imp ψ φ))) (ax3 ψ φ)

private lemma luk_perm {P : Type u} (φ ψ χ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.imp φ (.imp ψ χ)) (.imp ψ (.imp φ χ))) :=
  mp (mp (ax2 (.imp φ (.imp ψ χ)) (.imp (.imp (.imp ψ χ) χ) (.imp φ χ)) (.imp ψ (.imp φ χ)))
      (ax2 φ (.imp ψ χ) χ))
    (mp (ax2 ψ (.imp (.imp ψ χ) χ) (.imp φ χ)) (luk_assert ψ χ))

private lemma luk_pref {P : Type u} {ψ χ : LukasiewiczFormula P} (φ : LukasiewiczFormula P)
    (h : LukasiewiczProv (.imp ψ χ)) : LukasiewiczProv (.imp (.imp φ ψ) (.imp φ χ)) :=
  mp (mp (luk_perm (.imp φ ψ) (.imp ψ χ) (.imp φ χ)) (ax2 φ ψ χ)) h

private lemma luk_suff {P : Type u} {φ ψ : LukasiewiczFormula P} (χ : LukasiewiczFormula P)
    (h : LukasiewiczProv (.imp φ ψ)) : LukasiewiczProv (.imp (.imp ψ χ) (.imp φ χ)) :=
  mp (ax2 φ ψ χ) h

/-- Transitivity of implication in Łukasiewicz propositional logic. -/
theorem lukasiewiczProv_trans {P : Type u} {φ ψ χ : LukasiewiczFormula P}
    (h1 : LukasiewiczProv (.imp φ ψ)) (h2 : LukasiewiczProv (.imp ψ χ)) :
    LukasiewiczProv (.imp φ χ) := mp (luk_suff χ h1) h2

private lemma luk_ex_falso {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp .bot φ) :=
  mp (ax4 φ .bot) (mp (ax1 (.imp .bot .bot) (.neg φ)) (lukasiewiczProv_imp_self .bot))

private lemma luk_dni {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp φ (.neg (.neg φ))) := luk_assert φ .bot

private lemma luk_dne {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.neg (.neg φ)) φ) :=
  mp (mp (luk_perm (.neg (.neg φ)) (.imp .bot φ) φ) (ax3 φ .bot)) (luk_ex_falso φ)

private lemma luk_neg_imp_flip {P : Type u} (φ ψ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.imp (.neg φ) ψ) (.imp (.neg ψ) φ)) :=
  lukasiewiczProv_trans (luk_pref (.neg φ) (luk_dni ψ)) (ax4 φ (.neg ψ))

private lemma luk_contrapos_equiv {P : Type u} {φ ψ : LukasiewiczFormula P}
    (h : LukasiewiczProv (.imp φ ψ)) : LukasiewiczProv (.imp (.neg ψ) (.neg φ)) :=
  mp (ax2 φ ψ .bot) h

private lemma luk_add_cong {P : Type u} {φ₁ φ₂ ψ₁ ψ₂ : LukasiewiczFormula P}
    (h1 : LukasiewiczProv (.imp φ₁ φ₂)) (h2 : LukasiewiczProv (.imp ψ₁ ψ₂)) :
    LukasiewiczProv (.imp (.add φ₁ ψ₁) (.add φ₂ ψ₂)) :=
  lukasiewiczProv_trans (luk_suff ψ₁ (luk_contrapos_equiv h1)) (luk_pref (.neg φ₂) h2)

private lemma luk_assoc_lr {P : Type u} (a b c : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.add (.add a b) c) (.add a (.add b c))) :=
  lukasiewiczProv_trans (luk_neg_imp_flip (.imp (.neg a) b) c)
    (lukasiewiczProv_trans (luk_perm (.neg c) (.neg a) b)
      (luk_pref (.neg a) (luk_neg_imp_flip c b)))

private lemma luk_assoc_rl {P : Type u} (a b c : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.add a (.add b c)) (.add (.add a b) c)) :=
  lukasiewiczProv_trans (luk_pref (.neg a) (luk_neg_imp_flip b c))
    (lukasiewiczProv_trans (luk_perm (.neg a) (.neg c) b)
      (luk_neg_imp_flip c (.imp (.neg a) b)))

private lemma luk_join_to_imp {P : Type u} (a b : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.add (.neg (.add (.neg a) b)) b) (.imp (.imp a b) b)) :=
  lukasiewiczProv_trans (luk_suff b (luk_dni (.add (.neg a) b)))
    (luk_suff b (luk_suff b (luk_dne a)))

private lemma luk_imp_to_join {P : Type u} (a b : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.imp (.imp a b) b) (.add (.neg (.add (.neg a) b)) b)) :=
  lukasiewiczProv_trans (luk_suff b (luk_suff b (luk_dni a)))
    (luk_suff b (luk_dne (.add (.neg a) b)))

/-- Congruence setoid on `LukasiewiczFormula P`: `φ ≈ ψ ↔ ⊢_L (φ → ψ) ∧ ⊢_L (ψ → φ)`. -/
@[expose]
def lindenbaumSetoid (P : Type u) : Setoid (LukasiewiczFormula P) where
  r (φ ψ : LukasiewiczFormula P) :=
    LukasiewiczProv (.imp φ ψ) ∧ LukasiewiczProv (.imp ψ φ)
  iseqv :=
    { refl := fun φ ↦ ⟨lukasiewiczProv_imp_self φ, lukasiewiczProv_imp_self φ⟩
      symm := fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
        ⟨lukasiewiczProv_trans h1 h3, lukasiewiczProv_trans h4 h2⟩ }

/-- Definitional relation equality for `lindenbaumSetoid P`. -/
theorem lindenbaumSetoid_def (P : Type u) :
    (lindenbaumSetoid P).r =
      fun φ ψ ↦ LukasiewiczProv (.imp φ ψ) ∧ LukasiewiczProv (.imp ψ φ) := rfl

/-- Relation characterization for `lindenbaumSetoid P`. -/
theorem lindenbaumSetoid_rel_iff {P : Type u} (φ ψ : LukasiewiczFormula P) :
    (lindenbaumSetoid P).r φ ψ ↔
      LukasiewiczProv (.imp φ ψ) ∧ LukasiewiczProv (.imp ψ φ) := Iff.rfl

/-- Lindenbaum–Tarski quotient algebra of `LukasiewiczFormula P`. -/
@[expose]
def LindenbaumMV (P : Type u) : Type u := Quotient (lindenbaumSetoid P)

/-- Definitional unfolding of `LindenbaumMV P`. -/
theorem lindenbaumMV_def (P : Type u) :
    LindenbaumMV P = Quotient (lindenbaumSetoid P) := rfl

/-- Canonical quotient projection `LukasiewiczFormula P → LindenbaumMV P`. -/
@[expose]
def lindenbaumMk {P : Type u} (φ : LukasiewiczFormula P) : LindenbaumMV P :=
  Quotient.mk (lindenbaumSetoid P) φ

/-- Definitional unfolding of `lindenbaumMk`. -/
theorem lindenbaumMk_def {P : Type u} (φ : LukasiewiczFormula P) :
    lindenbaumMk φ = Quotient.mk (lindenbaumSetoid P) φ := rfl

/-- Surjectivity of `lindenbaumMk`. -/
theorem lindenbaumMk_surjective (P : Type u) :
    Function.Surjective (@lindenbaumMk P) := Quotient.mk_surjective

/-- Equivalence characterization in `LindenbaumMV P`. -/
@[grind =]
theorem lindenbaumMk_eq_iff {P : Type u} {φ ψ : LukasiewiczFormula P} :
    lindenbaumMk φ = lindenbaumMk ψ ↔
      LukasiewiczProv (.imp φ ψ) ∧ LukasiewiczProv (.imp ψ φ) :=
  Quotient.eq (r := lindenbaumSetoid P)

/-- Congruence of `lindenbaumSetoid P` under strong disjunction `.add`. -/
theorem lindenbaumSetoid_add_congr {P : Type u} {φ₁ φ₂ ψ₁ ψ₂ : LukasiewiczFormula P}
    (h₁ : (lindenbaumSetoid P).r φ₁ φ₂) (h₂ : (lindenbaumSetoid P).r ψ₁ ψ₂) :
    (lindenbaumSetoid P).r (.add φ₁ ψ₁) (.add φ₂ ψ₂) := by
  rw [lindenbaumSetoid_rel_iff] at h₁ h₂ ⊢
  exact ⟨luk_add_cong h₁.1 h₂.1, luk_add_cong h₁.2 h₂.2⟩

/-- Congruence of `lindenbaumSetoid P` under negation `.neg`. -/
theorem lindenbaumSetoid_neg_congr {P : Type u} {φ ψ : LukasiewiczFormula P}
    (h : (lindenbaumSetoid P).r φ ψ) :
    (lindenbaumSetoid P).r (.neg φ) (.neg ψ) := by
  rw [lindenbaumSetoid_rel_iff] at h ⊢
  exact ⟨luk_contrapos_equiv h.2, luk_contrapos_equiv h.1⟩

/-- Canonical `MVAlgebra` instance on `LindenbaumMV P`. -/
instance instMVAlgebraLindenbaumMV (P : Type u) : _root_.MVAlgebra (LindenbaumMV P) where
  mvAdd := Quotient.lift₂ (fun φ ψ ↦ lindenbaumMk (.add φ ψ))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (lindenbaumSetoid_add_congr h₁ h₂)
  mvNeg := Quotient.lift (fun φ ↦ lindenbaumMk (.neg φ))
    fun _ _ h ↦ Quotient.sound (lindenbaumSetoid_neg_congr h)
  mvZero := lindenbaumMk .bot
  mvAdd_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact lindenbaumMk_eq_iff.mpr ⟨luk_assoc_lr a b c, luk_assoc_rl a b c⟩
  mvAdd_comm := by
    rintro ⟨a⟩ ⟨b⟩; exact lindenbaumMk_eq_iff.mpr ⟨luk_neg_imp_flip a b, luk_neg_imp_flip b a⟩
  mvAdd_zero := by rintro ⟨a⟩; exact lindenbaumMk_eq_iff.mpr ⟨luk_dne a, luk_dni a⟩
  mvNeg_neg := by rintro ⟨a⟩; exact lindenbaumMk_eq_iff.mpr ⟨luk_dne a, luk_dni a⟩
  mvAdd_neg_zero := by
    rintro ⟨a⟩
    exact lindenbaumMk_eq_iff.mpr
      ⟨mp (ax1 (.neg .bot) (.add a (.neg .bot))) (lukasiewiczProv_imp_self .bot),
        ax1 (.neg .bot) (.neg a)⟩
  lukasiewicz := by
    rintro ⟨a⟩ ⟨b⟩
    exact lindenbaumMk_eq_iff.mpr
      ⟨lukasiewiczProv_trans (luk_join_to_imp a b)
          (lukasiewiczProv_trans (ax3 a b) (luk_imp_to_join b a)),
       lukasiewiczProv_trans (luk_join_to_imp b a)
          (lukasiewiczProv_trans (ax3 b a) (luk_imp_to_join a b))⟩

/-- Zero in `LindenbaumMV P` equals `lindenbaumMk .bot`. -/
@[simp, grind =] theorem lindenbaumMk_bot {P : Type u} :
    lindenbaumMk (.bot : LukasiewiczFormula P) = mvZero := rfl

/-- Negation in `LindenbaumMV P` commutes with `lindenbaumMk`. -/
@[simp, grind =] theorem lindenbaumMk_neg {P : Type u} (φ : LukasiewiczFormula P) :
    lindenbaumMk (.neg φ) = mvNeg (lindenbaumMk φ) := rfl

/-- Strong disjunction in `LindenbaumMV P` commutes with `lindenbaumMk`. -/
@[simp, grind =] theorem lindenbaumMk_add {P : Type u} (φ ψ : LukasiewiczFormula P) :
    lindenbaumMk (.add φ ψ) = mvAdd (lindenbaumMk φ) (lindenbaumMk ψ) := rfl

/-- Implication in `LindenbaumMV P` commutes with `lindenbaumMk`. -/
@[simp, grind =] theorem lindenbaumMk_imp {P : Type u} (φ ψ : LukasiewiczFormula P) :
    lindenbaumMk (.imp φ ψ) = mvImp (lindenbaumMk φ) (lindenbaumMk ψ) := by
  change lindenbaumMk (.imp φ ψ) = lindenbaumMk (.add (.neg φ) ψ)
  exact lindenbaumMk_eq_iff.mpr ⟨luk_suff ψ (luk_dne φ), luk_suff ψ (luk_dni φ)⟩

/-- Canonical evaluation in `LindenbaumMV P` recovers `lindenbaumMk φ`. -/
theorem evalMV_lindenbaumCanonVal {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczFormula.evalMV (fun p ↦ lindenbaumMk (.var p)) φ = lindenbaumMk φ := by
  induction φ with
  | var _ => rfl
  | bot => exact lindenbaumMk_bot.symm
  | imp φ ψ ih₁ ih₂ => rw [LukasiewiczFormula.evalMV_imp, ih₁, ih₂, lindenbaumMk_imp]

/-- Fundamental Lindenbaum equivalence: `lindenbaumMk φ = 1 ↔ LukasiewiczProv φ`. -/
theorem lindenbaumMk_eq_one_iff {P : Type u} (φ : LukasiewiczFormula P) :
    lindenbaumMk φ = mvOne ↔ LukasiewiczProv φ := by
  change lindenbaumMk φ = lindenbaumMk (.neg .bot) ↔ LukasiewiczProv φ
  rw [lindenbaumMk_eq_iff]
  exact ⟨fun ⟨_, h2⟩ ↦ mp h2 (lukasiewiczProv_imp_self .bot),
    fun h ↦ ⟨mp (ax1 (.neg .bot) φ) (lukasiewiczProv_imp_self .bot),
      mp (ax1 φ (.neg .bot)) h⟩⟩

end LindenbaumAlgebra

section Completeness

private lemma valid_mvAlgebra_of_valid_isPseudoMVChain {P : Type u} (φ : LukasiewiczFormula P)
    (hchain : ∀ (C : Type u) [_root_.MVAlgebra C],
      @PseudoMVAlgebra.IsPseudoMVChain C (MVAlgebra.toPseudoMVAlgebra C) →
        ∀ (v : P → C), LukasiewiczFormula.evalMV v φ = mvOne) :
    ∀ (A : Type u) [_root_.MVAlgebra A] (v : P → A), LukasiewiczFormula.evalMV v φ = mvOne := by
  intro A _ v
  obtain ⟨ι, C, instC, hCchain, Φ, hΦ_inj, _, hΦ_zero, hΦ_neg, hΦ_add⟩ :=
    mvAlgebra_changSubdirect_linearChains A
  apply hΦ_inj
  funext i
  let _ : _root_.MVAlgebra (C i) := instC i
  let Φi : MVHom A (C i) := ⟨fun a ↦ Φ a i, hΦ_zero i, fun a ↦ hΦ_neg a i,
    fun a b ↦ hΦ_add a b i⟩
  change Φi (LukasiewiczFormula.evalMV v φ) = Φi mvOne
  rw [mvHom_map_evalMV, Φi.map_mvOne]
  exact hchain (C i) (hCchain i) (Φi ∘ v)

private lemma lukasiewiczProv_of_valid_mvAlgebra {P : Type u} (φ : LukasiewiczFormula P)
    (hmv : ∀ (A : Type u) [_root_.MVAlgebra A] (v : P → A),
      LukasiewiczFormula.evalMV v φ = mvOne) :
    LukasiewiczProv φ := by
  have hcanon := hmv (LindenbaumMV P) (fun p ↦ lindenbaumMk (.var p))
  rw [evalMV_lindenbaumCanonVal] at hcanon
  exact (lindenbaumMk_eq_one_iff φ).mp hcanon

/-- **Chang's Completeness Equivalence** (3-way `List.TFAE`) for infinite-valued Łukasiewicz
propositional logic: derivability `⊢_L φ`, validity in all MV-algebras in `Type u`, and
validity in all linearly ordered MV-chains (`@PseudoMVAlgebra.IsPseudoMVChain`) in `Type u` are
pairwise equivalent. -/
theorem lukasiewiczProv_tfae {P : Type u} (φ : LukasiewiczFormula P) :
    List.TFAE
      [LukasiewiczProv φ,
       ∀ (A : Type u) [_root_.MVAlgebra A] (v : P → A), LukasiewiczFormula.evalMV v φ = mvOne,
       ∀ (C : Type u) [_root_.MVAlgebra C],
         @PseudoMVAlgebra.IsPseudoMVChain C (MVAlgebra.toPseudoMVAlgebra C) →
           ∀ (v : P → C), LukasiewiczFormula.evalMV v φ = mvOne] := by
  tfae_have 1 → 2 := fun h A _ v ↦ lukasiewiczProv_sound h v
  tfae_have 2 → 3 := fun h C _ _ v ↦ h C v
  tfae_have 3 → 2 := valid_mvAlgebra_of_valid_isPseudoMVChain φ
  tfae_have 2 → 1 := lukasiewiczProv_of_valid_mvAlgebra φ
  tfae_finish

/-- Algebraic completeness over arbitrary MV-algebras in `Type u`. -/
theorem lukasiewiczProv_iff_forall_mvAlgebra {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczProv φ ↔
      ∀ (A : Type u) [_root_.MVAlgebra A] (v : P → A), LukasiewiczFormula.evalMV v φ = mvOne :=
  (lukasiewiczProv_tfae φ).out 1 2

/-- Chang completeness over linearly ordered MV-chains in `Type u`. -/
theorem lukasiewiczProv_iff_forall_isPseudoMVChain {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczProv φ ↔
      ∀ (C : Type u) [_root_.MVAlgebra C],
        @PseudoMVAlgebra.IsPseudoMVChain C (MVAlgebra.toPseudoMVAlgebra C) →
          ∀ (v : P → C), LukasiewiczFormula.evalMV v φ = mvOne :=
  (lukasiewiczProv_tfae φ).out 1 3

/-- Algebraic-to-chain validity equivalence via Chang's subdirect representation. -/
theorem forall_evalMV_eq_one_iff_isPseudoMVChain {P : Type u} (φ : LukasiewiczFormula P) :
    (∀ (A : Type u) [_root_.MVAlgebra A] (v : P → A), LukasiewiczFormula.evalMV v φ = mvOne) ↔
      (∀ (C : Type u) [_root_.MVAlgebra C],
        @PseudoMVAlgebra.IsPseudoMVChain C (MVAlgebra.toPseudoMVAlgebra C) →
          ∀ (v : P → C), LukasiewiczFormula.evalMV v φ = mvOne) :=
  (lukasiewiczProv_tfae φ).out 2 3

/-- Positive syntactic witness: `⊢_L ¬¬φ → φ`. -/
theorem lukasiewiczProv_dne {P : Type u} (φ : LukasiewiczFormula P) :
    LukasiewiczProv (.imp (.neg (.neg φ)) φ) := luk_dne φ

/-- Negative syntactic witness: falsum `⊥` is not provable in Łukasiewicz logic. -/
theorem not_lukasiewiczProv_bot {P : Type u} :
    ¬ LukasiewiczProv (.bot : LukasiewiczFormula P) := by
  intro h
  have h01 := lukasiewiczProv_sound_unitInterval h (fun _ ↦ 0)
  change @mvZero unitInterval (instMVAlgebraIcc (1 : ℝ)) = 1 at h01
  have hzero : (↑(@mvZero unitInterval (instMVAlgebraIcc (1 : ℝ))) : ℝ) = 0 := coe_mvZero_icc
  have hval : (0 : ℝ) = 1 := hzero.symm.trans (congrArg Subtype.val h01)
  norm_num at hval

/-- Negative syntactic witness: no propositional variable is provable in Łukasiewicz logic. -/
theorem not_lukasiewiczProv_var {P : Type u} (p : P) :
    ¬ LukasiewiczProv (.var p) := by
  intro h
  have h01 := lukasiewiczProv_sound_unitInterval h (fun _ ↦ 0)
  change (0 : unitInterval) = 1 at h01
  exact zero_ne_one (congrArg Subtype.val h01)

end Completeness

end LukasiewiczLogic

end PaperLib.Logic.GodelFuzzyQE
