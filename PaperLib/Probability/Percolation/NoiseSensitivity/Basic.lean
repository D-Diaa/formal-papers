module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Statistics.Dependence.Correlation
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Hypercube Spin Configurations, Automorphisms, Noise Couplings, Sensitivity, and Stability

Foundational carrier, symmetry, product-measure, and noise-coupling API on $\{-1, 1\}^\iota$:
`Spin`, `flipSpinCoord`, `spinPivotalSet`, `spinPivotalFinset`, `permSpinConfig`, `coordAutGroup`,
`IsCoordTransitive`, `reindexSpinConfig`, `spinUniformMeasure`, `hypercubeUniformMeasure`,
`resampleSpinConfig`, `spinNoisePairMeasure`, `hypercubeNoiseCoupling`, `noiseCorr`,
`noiseDisagreeProb`, `IsNoiseSensitiveSeq`, `IsNoiseStableSeq`, `IsOOneCloseSeq`, `spinDictator`,
and `spinParity`.

## Main declarations

* `PaperLib.ProbabilityTheory.Spin`, `PaperLib.ProbabilityTheory.negSpin`,
  `PaperLib.ProbabilityTheory.posSpin`, `PaperLib.ProbabilityTheory.spinEquivBool`,
  `PaperLib.ProbabilityTheory.flipSpinCoord`, `PaperLib.ProbabilityTheory.spinPivotalSet`,
  `PaperLib.ProbabilityTheory.spinPivotalFinset`.
* `PaperLib.ProbabilityTheory.permSpinConfig`, `PaperLib.ProbabilityTheory.coordAutGroup`,
  `PaperLib.ProbabilityTheory.IsCoordTransitive`, `PaperLib.ProbabilityTheory.reindexSpinConfig`.
* `PaperLib.ProbabilityTheory.spinUniformMeasure`,
  `PaperLib.ProbabilityTheory.hypercubeUniformMeasure`,
  `PaperLib.ProbabilityTheory.resampleSpinConfig`,
  `PaperLib.ProbabilityTheory.spinNoisePairMeasure`,
  `PaperLib.ProbabilityTheory.hypercubeNoiseCoupling`,
  `PaperLib.ProbabilityTheory.noiseCorr`, `PaperLib.ProbabilityTheory.noiseDisagreeProb`,
  `PaperLib.ProbabilityTheory.IsNoiseSensitiveSeq`, `PaperLib.ProbabilityTheory.IsNoiseStableSeq`,
  `PaperLib.ProbabilityTheory.IsOOneCloseSeq`, `PaperLib.ProbabilityTheory.spinDictator`,
  `PaperLib.ProbabilityTheory.spinParity`.

## References

* I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications
  to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, DOI `10.1007/bf02698830`.
* C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Cambridge
  University Press, 2014, DOI `10.1017/cbo9781139924160`.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
-/

public section
universe u
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace PaperLib.ProbabilityTheory

/-! ### 1. The two-point spin carrier `Spin` -/
section SpinCarrier
/-- The two-point spin carrier $\{-1, 1\} \subseteq \mathbb{Z}$. -/
abbrev Spin : Type := ↥({-1, 1} : Set ℤ)

/-- Negative spin `-1`. -/ @[expose] def negSpin : Spin := ⟨-1, by simp⟩

/-- Positive spin `+1`. -/ @[expose] def posSpin : Spin := ⟨1, by simp⟩

/-- Cast of `negSpin`. -/ @[simp, grind =] theorem coe_negSpin : (negSpin : ℤ) = -1 := rfl

/-- Cast of `posSpin`. -/ @[simp, grind =] theorem coe_posSpin : (posSpin : ℤ) = 1 := rfl

/-- `negSpin ≠ posSpin`. -/ theorem negSpin_ne_posSpin : negSpin ≠ posSpin := by decide

/-- `posSpin ≠ negSpin`. -/ theorem posSpin_ne_negSpin : posSpin ≠ negSpin :=
  negSpin_ne_posSpin.symm

/-- `negSpin < posSpin`. -/ theorem negSpin_lt_posSpin : negSpin < posSpin := by decide

/-- Every element of `Spin` is either `negSpin` or `posSpin`. -/
theorem eq_negSpin_or_eq_posSpin (s : Spin) : s = negSpin ∨ s = posSpin := by
  rcases s with ⟨v, hv⟩; rcases Set.mem_insert_iff.mp hv with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h1))

/-- `(s : ℤ) ^ 2 = 1`. -/ @[simp] theorem coe_spin_sq (s : Spin) : (s : ℤ) ^ 2 = 1 := by
  rcases eq_negSpin_or_eq_posSpin s with rfl | rfl <;> norm_num

/-- Real spin square is `1`. -/ @[simp]
theorem real_coe_spin_sq (s : Spin) : ((s : ℤ) : ℝ) ^ 2 = 1 := by
  rcases eq_negSpin_or_eq_posSpin s with rfl | rfl <;> norm_num

/-- `Finset.univ` on `Spin` consists of `{negSpin, posSpin}`. -/
theorem univ_spin : (Finset.univ : Finset Spin) = {negSpin, posSpin} := by
  ext s; simp [eq_negSpin_or_eq_posSpin s]

/-- `Fintype.card Spin = 2`. -/ theorem card_spin : Fintype.card Spin = 2 := by
  rw [← Finset.card_univ, univ_spin, Finset.card_pair negSpin_ne_posSpin]

instance instNegSpin : Neg Spin :=
  ⟨fun s ↦ ⟨-(s : ℤ), by rcases eq_negSpin_or_eq_posSpin s with rfl | rfl <;> simp⟩⟩

/-- Cast of `-s`. -/ @[simp, grind =] theorem coe_neg_spin (s : Spin) : ((-s : Spin) : ℤ) = -s :=
  rfl

instance instInvolutiveNegSpin : InvolutiveNeg Spin :=
  ⟨fun s ↦ Subtype.ext (neg_neg (s : ℤ))⟩

/-- `-negSpin = posSpin`. -/ @[simp, grind =] theorem neg_negSpin : -negSpin = posSpin := by
  ext; simp

/-- `-posSpin = negSpin`. -/ @[simp, grind =] theorem neg_posSpin : -posSpin = negSpin := by
  ext; simp

/-- No spin equals its own negation. -/
theorem neg_spin_ne_self (s : Spin) : -s ≠ s := by
  rcases eq_negSpin_or_eq_posSpin s with rfl | rfl; exacts [posSpin_ne_negSpin, negSpin_ne_posSpin]

/-- Spin negation is strictly antitone with respect to `-1 < 1`. -/
theorem strictAnti_neg_spin : StrictAnti (Neg.neg : Spin → Spin) :=
  fun _ _ hst ↦ neg_lt_neg (α := ℤ) hst

instance instOneSpin : One Spin := ⟨posSpin⟩

/-- `(1 : Spin) = posSpin`. -/ @[simp] theorem one_spin_eq_posSpin : (1 : Spin) = posSpin := rfl

instance instMulSpin : Mul Spin := ⟨fun s t ↦ ⟨(s : ℤ) * (t : ℤ), by
  rcases eq_negSpin_or_eq_posSpin s with rfl | rfl <;>
    rcases eq_negSpin_or_eq_posSpin t with rfl | rfl <;> simp⟩⟩

/-- Integer coercion commutes with spin multiplication. -/
@[simp, grind =] theorem coe_mul_spin (s t : Spin) : ((s * t : Spin) : ℤ) = (s : ℤ) * (t : ℤ) := rfl

instance instCommGroupSpin : CommGroup Spin where
  mul := (· * ·); one := 1; inv s := s
  mul_assoc a b c := Subtype.ext (mul_assoc (a : ℤ) (b : ℤ) (c : ℤ))
  one_mul a := Subtype.ext (one_mul (a : ℤ)); mul_one a := Subtype.ext (mul_one (a : ℤ))
  inv_mul_cancel a := Subtype.ext <| by rcases eq_negSpin_or_eq_posSpin a with rfl | rfl <;> simp
  mul_comm a b := Subtype.ext (mul_comm (a : ℤ) (b : ℤ))

/-- Integer coercion commutes with finite products in `Spin`. -/
@[simp] theorem coe_prod_spin {ι : Type*} (S : Finset ι) (g : ι → Spin) :
    ((∏ i ∈ S, g i : Spin) : ℤ) = ∏ i ∈ S, (g i : ℤ) := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, coe_mul_spin, ih]

/-- `negSpin ≤ s`. -/ theorem negSpin_le (s : Spin) : negSpin ≤ s := by
  rcases eq_negSpin_or_eq_posSpin s with rfl | rfl; exacts [le_rfl, negSpin_lt_posSpin.le]

/-- `s ≤ posSpin`. -/ theorem le_posSpin (s : Spin) : s ≤ posSpin := by
  rcases eq_negSpin_or_eq_posSpin s with rfl | rfl; exacts [negSpin_lt_posSpin.le, le_rfl]

instance instBoundedOrderSpin : BoundedOrder Spin :=
  { top := posSpin, bot := negSpin, le_top := le_posSpin, bot_le := negSpin_le }

/-- Order isomorphism `Spin ≃o Bool` sending `negSpin ↦ false` and `posSpin ↦ true`. -/
@[expose] def spinEquivBool : Spin ≃o Bool where
  toFun s := decide (s = posSpin); invFun b := if b then posSpin else negSpin
  left_inv s := by rcases eq_negSpin_or_eq_posSpin s with rfl | rfl <;> simp [negSpin_ne_posSpin]
  right_inv b := by cases b <;> simp [negSpin_ne_posSpin]
  map_rel_iff' {s t} := by
    rcases eq_negSpin_or_eq_posSpin s with rfl | rfl <;>
      rcases eq_negSpin_or_eq_posSpin t with rfl | rfl <;>
      simp [negSpin_ne_posSpin, negSpin_lt_posSpin.le, not_le.mpr negSpin_lt_posSpin]

/-- Evaluation of `spinEquivBool`. -/ @[simp, grind =]
theorem spinEquivBool_apply (s : Spin) : spinEquivBool s = decide (s = posSpin) := rfl

/-- Evaluation of `spinEquivBool.symm`. -/ @[simp, grind =]
theorem spinEquivBool_symm_apply (b : Bool) :
    spinEquivBool.symm b = if b then posSpin else negSpin := rfl
end SpinCarrier

/-! ### 2. Coordinate flips, pivotal sets, automorphisms, and transitivity -/

section CoordFlipsAndAut
variable {ι α : Type*}
/-- Single-coordinate spin flip $\omega^{\oplus i}$ negating coordinate $i$ of $\omega$. -/
noncomputable def flipSpinCoord (ω : ι → Spin) (i : ι) : ι → Spin := by
  classical exact Function.update ω i (-ω i)

/-- Unfolding `flipSpinCoord`. -/ theorem flipSpinCoord_def (ω : ι → Spin) (i : ι) :
    flipSpinCoord ω i = @Function.update ι (fun _ ↦ Spin) (Classical.decEq ι) ω i (-ω i) := (rfl)

/-- Flip at `i` negates `ω i`. -/ @[simp, grind =]
theorem flipSpinCoord_same (ω : ι → Spin) (i : ι) : flipSpinCoord ω i i = -ω i := by
  classical simp [flipSpinCoord_def]

/-- Flip at `i` preserves `j ≠ i`. -/ @[grind =]
theorem flipSpinCoord_of_ne (ω : ι → Spin) {i j : ι} (h : j ≠ i) : flipSpinCoord ω i j = ω j := by
  classical exact Function.update_of_ne h (-ω i) ω

/-- Involution of `flipSpinCoord`. -/ @[simp, grind =]
theorem flipSpinCoord_flipSpinCoord (ω : ι → Spin) (i : ι) :
    flipSpinCoord (flipSpinCoord ω i) i = ω := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · rw [flipSpinCoord_of_ne _ hji, flipSpinCoord_of_ne _ hji]

/-- Negation equivariance of `flipSpinCoord`. -/ theorem flipSpinCoord_neg (ω : ι → Spin)
    (i : ι) : flipSpinCoord (-ω) i = -flipSpinCoord ω i := by
  ext j; by_cases hji : j = i; · subst hji; simp
  · simp [flipSpinCoord_of_ne _ hji]

/-- Measurability of `flipSpinCoord`. -/ theorem measurable_flipSpinCoord (i : ι) :
    Measurable (fun ω : ι → Spin ↦ flipSpinCoord ω i) := by
  refine Measurable.of_eval fun j ↦ ?_; by_cases hji : j = i
  · subst hji; rw [show (fun ω : ι → Spin ↦ flipSpinCoord ω j j) =
      (Neg.neg : Spin → Spin) ∘ fun ω ↦ ω j by ext; simp]
    exact (measurable_of_countable _).comp (measurable_pi_apply j)
  · simpa only [flipSpinCoord_of_ne _ hji] using measurable_pi_apply j

/-- Pivotal set $P_f(\omega) = \{i \in \iota : f(\omega^{\oplus i}) \ne f(\omega)\}$. -/
def spinPivotalSet (f : (ι → Spin) → α) (ω : ι → Spin) : Set ι := {i | f (flipSpinCoord ω i) ≠ f ω}

/-- Unfolding `spinPivotalSet`. -/ theorem spinPivotalSet_def (f : (ι → Spin) → α) (ω : ι → Spin) :
    spinPivotalSet f ω = {i : ι | f (flipSpinCoord ω i) ≠ f ω} := (rfl)

/-- Membership in `spinPivotalSet`. -/ @[simp, grind =]
theorem mem_spinPivotalSet {f : (ι → Spin) → α} {ω : ι → Spin} {i : ι} :
    i ∈ spinPivotalSet f ω ↔ f (flipSpinCoord ω i) ≠ f ω := Iff.rfl

/-- Finite pivotal set $P_f(\omega)$ as a `Finset ι` over a finite index type. -/
noncomputable def spinPivotalFinset [Fintype ι] (f : (ι → Spin) → α) (ω : ι → Spin) : Finset ι := by
  classical exact (spinPivotalSet f ω).toFinset

/-- Explicit filter representation of `spinPivotalFinset`. -/
theorem spinPivotalFinset_def [Fintype ι] (f : (ι → Spin) → α) (ω : ι → Spin) :
    spinPivotalFinset f ω = Finset.univ.filter (fun i ↦
      @decide (f (flipSpinCoord ω i) ≠ f ω) (Classical.propDecidable _)) := by
  ext i; classical simp [spinPivotalFinset]

/-- Membership in `spinPivotalFinset`. -/ @[simp, grind =]
theorem mem_spinPivotalFinset [Fintype ι] {f : (ι → Spin) → α} {ω : ι → Spin} {i : ι} :
    i ∈ spinPivotalFinset f ω ↔ f (flipSpinCoord ω i) ≠ f ω := by classical simp [spinPivotalFinset]

/-- Set coercion of `spinPivotalFinset`. -/ @[simp]
theorem coe_spinPivotalFinset [Fintype ι] (f : (ι → Spin) → α) (ω : ι → Spin) :
    (spinPivotalFinset f ω : Set ι) = spinPivotalSet f ω := by ext; simp

/-- Left coordinate-relabeling action $(\sigma \cdot \omega)_i = \omega_{\sigma^{-1}(i)}$. -/
def permSpinConfig (σ : Equiv.Perm ι) (ω : ι → Spin) : ι → Spin := fun i ↦ ω (σ⁻¹ i)

/-- Unfolding `permSpinConfig`. -/ theorem permSpinConfig_def (σ : Equiv.Perm ι) (ω : ι → Spin) :
    permSpinConfig σ ω = fun i ↦ ω (σ⁻¹ i) := (rfl)

/-- Evaluation of `permSpinConfig`. -/ @[simp, grind =]
theorem permSpinConfig_apply (σ : Equiv.Perm ι) (ω : ι → Spin) (i : ι) :
    permSpinConfig σ ω i = ω (σ⁻¹ i) := (rfl)

/-- Identity action. -/ @[simp]
theorem permSpinConfig_one (ω : ι → Spin) : permSpinConfig 1 ω = ω := (rfl)

/-- Composition law for `permSpinConfig`. -/ theorem permSpinConfig_mul (σ τ : Equiv.Perm ι)
    (ω : ι → Spin) : permSpinConfig (σ * τ) ω = permSpinConfig σ (permSpinConfig τ ω) := by
  ext; simp [mul_inv_rev]

/-- Inverse cancellation. -/ @[simp] theorem permSpinConfig_symm_permSpinConfig (σ : Equiv.Perm ι)
    (ω : ι → Spin) : permSpinConfig σ.symm (permSpinConfig σ ω) = ω := by ext; simp

/-- Negation equivariance. -/ theorem permSpinConfig_neg (σ : Equiv.Perm ι) (ω : ι → Spin) :
    permSpinConfig σ (-ω) = -permSpinConfig σ ω := (rfl)

/-- Equivariance of single-coordinate spin flips under coordinate permutations. -/
theorem permSpinConfig_flipSpinCoord (σ : Equiv.Perm ι) (ω : ι → Spin) (i : ι) :
    permSpinConfig σ (flipSpinCoord ω i) = flipSpinCoord (permSpinConfig σ ω) (σ i) := by
  ext j; by_cases hj : j = σ i
  · subst hj; simp
  · have hne : σ⁻¹ j ≠ i := fun h ↦ hj (by rw [← h]; simp)
    rw [permSpinConfig_apply, flipSpinCoord_of_ne _ hne, flipSpinCoord_of_ne _ hj,
      permSpinConfig_apply]

/-- Monotonicity of `permSpinConfig`. -/ theorem permSpinConfig_mono (σ : Equiv.Perm ι) :
    Monotone (permSpinConfig σ) := fun _ _ h i ↦ h (σ⁻¹ i)

/-- The coordinate automorphism subgroup $\mathrm{Aut}(f) \le \mathfrak{S}_\iota$. -/
def coordAutGroup (f : (ι → Spin) → α) : Subgroup (Equiv.Perm ι) where
  carrier := {σ : Equiv.Perm ι | ∀ ω, f (permSpinConfig σ ω) = f ω}
  one_mem' ω := by simp
  mul_mem' hσ hτ ω := by rw [permSpinConfig_mul, hσ, hτ]
  inv_mem' {σ} hσ ω := by
    have h := hσ (permSpinConfig σ⁻¹ ω)
    rw [← permSpinConfig_mul, mul_inv_cancel, permSpinConfig_one] at h; exact h.symm

/-- Carrier of `coordAutGroup`. -/ theorem coordAutGroup_def (f : (ι → Spin) → α) :
    (coordAutGroup f : Set (Equiv.Perm ι)) = {σ | ∀ ω, f (permSpinConfig σ ω) = f ω} := (rfl)

/-- Membership in `coordAutGroup`. -/ @[grind =]
theorem mem_coordAutGroup_iff {f : (ι → Spin) → α} {σ : Equiv.Perm ι} :
    σ ∈ coordAutGroup f ↔ ∀ ω, f (permSpinConfig σ ω) = f ω := Iff.rfl

/-- Right-pullback characterization of `coordAutGroup` via composition $\omega \circ \sigma$. -/
theorem mem_coordAutGroup_iff_comp {f : (ι → Spin) → α} {σ : Equiv.Perm ι} :
    σ ∈ coordAutGroup f ↔ ∀ ω, f (ω ∘ σ) = f ω := by
  rw [← Subgroup.inv_mem_iff, mem_coordAutGroup_iff]
  refine ⟨fun h ω ↦ ?_, fun h ω ↦ ?_⟩ <;> simpa [permSpinConfig_def, Function.comp_def] using h ω

/-- Coordinate transitivity. -/ def IsCoordTransitive (f : (ι → Spin) → α) : Prop :=
  MulAction.IsPretransitive (coordAutGroup f) ι

/-- Unfolding `IsCoordTransitive`. -/ theorem isCoordTransitive_def (f : (ι → Spin) → α) :
    IsCoordTransitive f = MulAction.IsPretransitive (coordAutGroup f) ι := (rfl)

/-- Explicit quantifier characterization of `IsCoordTransitive f`. -/
theorem isCoordTransitive_iff {f : (ι → Spin) → α} :
    IsCoordTransitive f ↔ ∀ i j : ι, ∃ σ ∈ coordAutGroup f, σ i = j := by
  rw [isCoordTransitive_def, MulAction.isPretransitive_iff]
  exact ⟨fun h i j ↦ let ⟨⟨σ, hσ⟩, hij⟩ := h i j; ⟨σ, hσ, hij⟩,
    fun h i j ↦ let ⟨σ, hσ, hij⟩ := h i j; ⟨⟨σ, hσ⟩, hij⟩⟩
end CoordFlipsAndAut

section GroupActionAndReindex
/-- Any function invariant under a pretransitive group action on `ι` is coordinate transitive. -/
theorem isCoordTransitive_of_mulAction {G ι α : Type*} [Group G] [MulAction G ι]
    [MulAction.IsPretransitive G ι] {f : (ι → Spin) → α}
    (hinv : ∀ (g : G) (ω : ι → Spin), f (fun i ↦ ω (g⁻¹ • i)) = f ω) : IsCoordTransitive f := by
  rw [isCoordTransitive_iff]; intro i j; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G i j
  exact ⟨MulAction.toPerm g, mem_coordAutGroup_iff.mpr fun ω ↦ hinv g ω, rfl⟩

/-- Coordinate transitivity holds iff $f$ is invariant under some pretransitive group action. -/
theorem isCoordTransitive_iff_exists_mulAction {ι : Type u} {α : Type*} {f : (ι → Spin) → α} :
    IsCoordTransitive f ↔ ∃ (G : Type u) (_ : Group G) (_ : MulAction G ι),
      MulAction.IsPretransitive G ι ∧ ∀ (g : G) (ω : ι → Spin), f (fun i ↦ ω (g⁻¹ • i)) = f ω := by
  refine ⟨fun h ↦ ⟨coordAutGroup f, inferInstance, inferInstance, h,
    fun g ω ↦ mem_coordAutGroup_iff.mp g.2 ω⟩, ?_⟩
  rintro ⟨G, hG, hAct, hPre, hinv⟩; exact @isCoordTransitive_of_mulAction G ι α hG hAct hPre f hinv
variable {ι κ α : Type*}
/-- Order isomorphism `(ι → Spin) ≃o (κ → Spin)` induced by `e : ι ≃ κ`. -/
def reindexSpinConfig (e : ι ≃ κ) : (ι → Spin) ≃o (κ → Spin) where
  toFun ω k := ω (e.symm k); invFun ω' i := ω' (e i)
  left_inv ω := funext fun i ↦ by simp
  right_inv ω' := funext fun k ↦ by simp
  map_rel_iff' := ⟨fun h i ↦ by simpa using h (e i), fun h k ↦ h (e.symm k)⟩

/-- Evaluation of `reindexSpinConfig e`. -/ @[simp, grind =]
theorem reindexSpinConfig_apply (e : ι ≃ κ) (ω : ι → Spin) (k : κ) :
    reindexSpinConfig e ω k = ω (e.symm k) := (rfl)

/-- Evaluation of `(reindexSpinConfig e).symm`. -/ @[simp, grind =]
theorem reindexSpinConfig_symm_apply (e : ι ≃ κ) (ω : κ → Spin) (i : ι) :
    (reindexSpinConfig e).symm ω i = ω (e i) := (rfl)

/-- Inverse of `reindexSpinConfig e`. -/ theorem reindexSpinConfig_symm (e : ι ≃ κ) :
    (reindexSpinConfig e).symm = reindexSpinConfig e.symm := (rfl)

/-- Equivariance of single-coordinate spin flips under `reindexSpinConfig`. -/
theorem reindexSpinConfig_flipSpinCoord (e : ι ≃ κ) (ω : ι → Spin) (i : ι) :
    reindexSpinConfig e (flipSpinCoord ω i) = flipSpinCoord (reindexSpinConfig e ω) (e i) := by
  ext k; by_cases hk : k = e i
  · subst hk; simp
  · have hne : e.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
    rw [reindexSpinConfig_apply, flipSpinCoord_of_ne _ hne, flipSpinCoord_of_ne _ hk,
      reindexSpinConfig_apply]

/-- Reindexing preserves monotonicity. -/ @[simp]
theorem monotone_comp_reindexSpinConfig_symm_iff [Preorder α] (e : ι ≃ κ) {f : (ι → Spin) → α} :
    Monotone (f ∘ (reindexSpinConfig e).symm) ↔ Monotone f := by
  refine ⟨fun hf ω₁ ω₂ hle ↦ ?_, fun hf ω₁ ω₂ hle ↦ hf ((reindexSpinConfig e).symm.monotone hle)⟩
  have h := hf ((reindexSpinConfig e).monotone hle)
  simp only [Function.comp_apply, OrderIso.symm_apply_apply] at h; exact h

/-- Reindexing preserves coordinate transitivity. -/ @[simp]
theorem isCoordTransitive_comp_reindexSpinConfig_symm_iff (e : ι ≃ κ) {f : (ι → Spin) → α} :
    IsCoordTransitive (f ∘ (reindexSpinConfig e).symm) ↔ IsCoordTransitive f := by
  simp only [isCoordTransitive_iff, mem_coordAutGroup_iff, Function.comp_apply]
  refine ⟨fun h i j ↦ ?_, fun h k₁ k₂ ↦ ?_⟩
  · obtain ⟨τ, hτ, hτij⟩ := h (e i) (e j); refine ⟨e.permCongr.symm τ, fun ω ↦ ?_, by simp [hτij]⟩
    have hEq : permSpinConfig (e.permCongr.symm τ) ω =
        (reindexSpinConfig e).symm (permSpinConfig τ (reindexSpinConfig e ω)) := by
      ext; simp [Equiv.permCongr_def]
    rw [hEq, hτ (reindexSpinConfig e ω), OrderIso.symm_apply_apply]
  · obtain ⟨σ, hσ, hσk⟩ := h (e.symm k₁) (e.symm k₂)
    refine ⟨e.permCongr σ, fun ω ↦ ?_, by simp [hσk]⟩
    have hEq : (reindexSpinConfig e).symm (permSpinConfig (e.permCongr σ) ω) =
        permSpinConfig σ ((reindexSpinConfig e).symm ω) := by ext; simp [Equiv.permCongr_def]
    rw [hEq, hσ]

/-- Reindexing preserves `(spinPivotalFinset ...).card`. -/ @[simp]
theorem card_spinPivotalFinset_comp_reindexSpinConfig_symm [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : (ι → Spin) → α) (ω : κ → Spin) :
    (spinPivotalFinset (f ∘ (reindexSpinConfig e).symm) ω).card =
      (spinPivotalFinset f ((reindexSpinConfig e).symm ω)).card := by
  have hEq : spinPivotalFinset (f ∘ (reindexSpinConfig e).symm) ω =
      (spinPivotalFinset f ((reindexSpinConfig e).symm ω)).map e.toEmbedding := by
    ext k; simp only [mem_spinPivotalFinset, Function.comp_apply, Finset.mem_map_equiv]
    have hflip := reindexSpinConfig_flipSpinCoord e.symm ω k
    simp only [reindexSpinConfig_symm] at hflip ⊢; rw [hflip]
  rw [hEq, Finset.card_map]
end GroupActionAndReindex

/-! ### 3. Uniform hypercube measure and the $\varepsilon$-resampling noise coupling -/

section NoiseCoupling
/-- The uniform probability measure $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ on `Spin`. -/
noncomputable def spinUniformMeasure : Measure Spin :=
  (1 / 2 : ℝ≥0) • Measure.dirac negSpin + (1 / 2 : ℝ≥0) • Measure.dirac posSpin

/-- Definitional expansion of `spinUniformMeasure`. -/
theorem spinUniformMeasure_def : spinUniformMeasure =
    (1 / 2 : ℝ≥0) • Measure.dirac negSpin + (1 / 2 : ℝ≥0) • Measure.dirac posSpin := (rfl)

instance instIsProbabilityMeasureSpinUniformMeasure : IsProbabilityMeasure spinUniformMeasure where
  measure_univ := by
    rw [spinUniformMeasure_def]
    simp only [add_apply, Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ .univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ← ENNReal.coe_add]; norm_num

/-- Singleton mass `1 / 2` under `spinUniformMeasure`. -/ @[simp]
theorem spinUniformMeasure_singleton (s : Spin) : spinUniformMeasure {s} = 1 / 2 := by
  rw [spinUniformMeasure_def]
  rcases eq_negSpin_or_eq_posSpin s with rfl | rfl <;> simp [negSpin_ne_posSpin, posSpin_ne_negSpin]

/-- Real singleton mass `1 / 2` under `spinUniformMeasure`. -/ @[simp]
theorem spinUniformMeasure_real_singleton (s : Spin) : spinUniformMeasure.real {s} = 1 / 2 := by
  rw [measureReal_def, spinUniformMeasure_singleton]; norm_num

/-- Integration against `spinUniformMeasure` averages evaluation at `negSpin` and `posSpin`. -/
theorem integral_spinUniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Spin → E) :
    ∫ s, g s ∂spinUniformMeasure = (1 / 2 : ℝ) • g negSpin + (1 / 2 : ℝ) • g posSpin := by
  rw [spinUniformMeasure_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

/-- Negation invariance of `spinUniformMeasure`. -/ @[simp]
theorem map_neg_spinUniformMeasure :
    spinUniformMeasure.map (Neg.neg : Spin → Spin) = spinUniformMeasure := by
  have hm : Measurable (Neg.neg : Spin → Spin) := measurable_of_countable _
  rw [spinUniformMeasure_def, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    neg_negSpin, neg_posSpin, add_comm]

/-- Pushing `spinUniformMeasure` forward along coercion `Spin → ℝ` yields `rademacherMeasure`. -/
theorem map_real_coe_spinUniformMeasure :
    spinUniformMeasure.map (fun s : Spin ↦ ((s : ℤ) : ℝ)) =
      TauCeti.Probability.rademacherMeasure := by
  have hm : Measurable (fun s : Spin ↦ ((s : ℤ) : ℝ)) := measurable_of_countable _
  rw [spinUniformMeasure_def, TauCeti.Probability.rademacherMeasure_eq, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm, Measure.map_dirac' hm]; simp

/-- Mean `0` of `spinUniformMeasure`. -/ @[simp]
theorem integral_real_coe_spinUniformMeasure : ∫ s : Spin, ((s : ℤ) : ℝ) ∂spinUniformMeasure = 0 :=
  by rw [integral_spinUniformMeasure]; norm_num

/-- Variance `1` of `spinUniformMeasure`. -/ @[simp]
theorem variance_real_coe_spinUniformMeasure :
    Var[fun s : Spin ↦ ((s : ℤ) : ℝ); spinUniformMeasure] = 1 := by
  have hv := variance_id_map ((measurable_of_countable (fun s : Spin ↦ ((s : ℤ) : ℝ))).aemeasurable
    (μ := spinUniformMeasure))
  rw [map_real_coe_spinUniformMeasure, TauCeti.Probability.variance_id_rademacherMeasure] at hv
  exact hv.symm

/-- The uniform product probability measure $\mu_0^{\otimes \iota}$ on `ι → Spin`. -/
noncomputable def hypercubeUniformMeasure (ι : Type*) : Measure (ι → Spin) :=
  Measure.infinitePi (fun _ : ι ↦ spinUniformMeasure)

/-- Unfolding `hypercubeUniformMeasure`. -/ theorem hypercubeUniformMeasure_def (ι : Type*) :
    hypercubeUniformMeasure ι = Measure.infinitePi (fun _ : ι ↦ spinUniformMeasure) := (rfl)

instance instIsProbabilityMeasureHypercubeUniformMeasure (ι : Type*) :
    IsProbabilityMeasure (hypercubeUniformMeasure ι) := by
  rw [hypercubeUniformMeasure_def]; infer_instance

/-- Over a finite index set `ι`, `hypercubeUniformMeasure ι` coincides with `Measure.pi`. -/
theorem hypercubeUniformMeasure_eq_pi (ι : Type*) [Fintype ι] :
    hypercubeUniformMeasure ι = Measure.pi (fun _ : ι ↦ spinUniformMeasure) :=
  Measure.infinitePi_eq_pi _

/-- Singleton mass `(1 / 2) ^ |ι|` under `hypercubeUniformMeasure`. -/ @[simp]
theorem hypercubeUniformMeasure_singleton {ι : Type*} [Fintype ι] (ω : ι → Spin) :
    hypercubeUniformMeasure ι {ω} = (1 / 2 : ℝ≥0∞) ^ Fintype.card ι := by
  rw [hypercubeUniformMeasure_def, Measure.infinitePi_singleton_of_fintype]; simp

/-- Real singleton mass `(1 / 2) ^ |ι|` under `hypercubeUniformMeasure`. -/ @[simp]
theorem hypercubeUniformMeasure_real_singleton {ι : Type*} [Fintype ι] (ω : ι → Spin) :
    (hypercubeUniformMeasure ι).real {ω} = (1 / 2 : ℝ) ^ Fintype.card ι := by
  rw [measureReal_def, hypercubeUniformMeasure_singleton]; norm_num

/-- Over a finite index set `ι`, the uniform probability of `E` is `Set.ncard E * (1 / 2) ^ |ι|`. -/
theorem hypercubeUniformMeasure_real_apply {ι : Type*} [Fintype ι] (E : Set (ι → Spin)) :
    (hypercubeUniformMeasure ι).real E = (Set.ncard E : ℝ) * (1 / 2 : ℝ) ^ Fintype.card ι := by
  classical
  let _ : Fintype (ι → Spin) := Fintype.ofFinite (ι → Spin)
  nth_rw 1 [show E = ⋃ ω ∈ E.toFinset, ({ω} : Set (ι → Spin)) by ext; simp]
  rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun ω _ ↦ measurableSet_singleton ω)]; simp [Set.ncard_eq_toFinset_card']

/-- Coordinate projections are mutually independent under `hypercubeUniformMeasure ι`. -/
theorem iIndepFun_eval_hypercubeUniformMeasure (ι : Type*) :
    iIndepFun (fun i (ω : ι → Spin) ↦ ω i) (hypercubeUniformMeasure ι) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Coordinate `i` has law `spinUniformMeasure` under `hypercubeUniformMeasure ι`. -/
theorem hasLaw_eval_hypercubeUniformMeasure (ι : Type*) (i : ι) :
    HasLaw (fun ω : ι → Spin ↦ ω i) spinUniformMeasure (hypercubeUniformMeasure ι) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

private lemma hasLaw_real_eval_hypercubeUniformMeasure (ι : Type*) (i : ι) :
    HasLaw (fun ω : ι → Spin ↦ ((ω i : ℤ) : ℝ)) TauCeti.Probability.rademacherMeasure
      (hypercubeUniformMeasure ι) := by
  have hm : Measurable (fun s : Spin ↦ ((s : ℤ) : ℝ)) := measurable_of_countable _
  refine ⟨(hm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
  change (hypercubeUniformMeasure ι).map ((fun s : Spin ↦ ((s : ℤ) : ℝ)) ∘ fun ω ↦ ω i) = _
  rw [← Measure.map_map hm (measurable_pi_apply i),
    (hasLaw_eval_hypercubeUniformMeasure ι i).map_eq, map_real_coe_spinUniformMeasure]

/-- Mean `0` of coordinate `i` under `hypercubeUniformMeasure`. -/ @[simp]
theorem integral_eval_hypercubeUniformMeasure (ι : Type*) (i : ι) :
    ∫ ω, ((ω i : ℤ) : ℝ) ∂hypercubeUniformMeasure ι = 0 := by
  simpa using (hasLaw_real_eval_hypercubeUniformMeasure ι i).integral_eq.trans
    TauCeti.Probability.integral_id_rademacherMeasure

/-- Variance `1` of coordinate `i` under `hypercubeUniformMeasure`. -/ @[simp]
theorem variance_eval_hypercubeUniformMeasure (ι : Type*) (i : ι) :
    Var[fun ω : ι → Spin ↦ ((ω i : ℤ) : ℝ); hypercubeUniformMeasure ι] = 1 :=
  (hasLaw_real_eval_hypercubeUniformMeasure ι i).variance_eq.trans
    TauCeti.Probability.variance_id_rademacherMeasure

/-- Global negation preserves `hypercubeUniformMeasure ι`. -/ @[simp]
theorem map_neg_hypercubeUniformMeasure (ι : Type*) :
    (hypercubeUniformMeasure ι).map (Neg.neg : (ι → Spin) → (ι → Spin)) =
      hypercubeUniformMeasure ι := by
  have hmap := Measure.infinitePi_map_pi (fun _ : ι ↦ spinUniformMeasure)
    (f := fun _ : ι ↦ (Neg.neg : Spin → Spin)) (fun _ ↦ measurable_of_countable _)
  rw [show (fun _ : ι ↦ spinUniformMeasure.map Neg.neg) = fun _ ↦ spinUniformMeasure by
    funext _; exact map_neg_spinUniformMeasure] at hmap; exact hmap

/-- Projecting along any injective map `j : κ → ι` pushes `hypercubeUniformMeasure ι` forward. -/
theorem map_comp_injective_hypercubeUniformMeasure {ι κ : Type*} (j : κ → ι)
    (hj : Function.Injective j) :
    (hypercubeUniformMeasure ι).map (fun ω k ↦ ω (j k)) = hypercubeUniformMeasure κ :=
  Measure.map_infinitePi_infinitePi_of_inj hj

/-- Permutation invariance of `hypercubeUniformMeasure`. -/ @[simp]
theorem map_permSpinConfig_hypercubeUniformMeasure {ι : Type*} (σ : Equiv.Perm ι) :
    (hypercubeUniformMeasure ι).map (permSpinConfig σ) = hypercubeUniformMeasure ι :=
  map_comp_injective_hypercubeUniformMeasure (⇑σ⁻¹) σ⁻¹.injective

/-- Reindexing pushforward of `hypercubeUniformMeasure`. -/ @[simp]
theorem map_reindexSpinConfig_hypercubeUniformMeasure {ι κ : Type*} (e : ι ≃ κ) :
    (hypercubeUniformMeasure ι).map (reindexSpinConfig e) = hypercubeUniformMeasure κ :=
  map_comp_injective_hypercubeUniformMeasure e.symm e.symm.injective

/-- Coordinatewise resampling of $\omega$ using $\omega'$ on $\{\xi_i = \mathrm{true}\}$. -/
def resampleSpinConfig {ι : Type*} (ω ω' : ι → Spin) (ξ : ι → Bool) : ι → Spin :=
  fun i ↦ if ξ i then ω' i else ω i

/-- Unfolding `resampleSpinConfig`. -/
theorem resampleSpinConfig_def {ι : Type*} (ω ω' : ι → Spin) (ξ : ι → Bool) :
    resampleSpinConfig ω ω' ξ = fun i ↦ if ξ i then ω' i else ω i := (rfl)

/-- Evaluation of `resampleSpinConfig`. -/ @[simp, grind =]
theorem resampleSpinConfig_apply {ι : Type*} (ω ω' : ι → Spin) (ξ : ι → Bool) (i : ι) :
    resampleSpinConfig ω ω' ξ i = if ξ i then ω' i else ω i := (rfl)

/-- Single-coordinate $\varepsilon$-resampling joint law $q_\varepsilon$ on `Spin × Spin`. -/
noncomputable def spinNoisePairMeasure (ε : unitInterval) : Measure (Spin × Spin) :=
  ((spinUniformMeasure.prod spinUniformMeasure).prod (bernoulliMeasure true false ε)).map
    (fun t : (Spin × Spin) × Bool ↦ (t.1.1, if t.2 then t.1.2 else t.1.1))

/-- Unfolding `spinNoisePairMeasure`. -/ theorem spinNoisePairMeasure_def (ε : unitInterval) :
    spinNoisePairMeasure ε =
      ((spinUniformMeasure.prod spinUniformMeasure).prod (bernoulliMeasure true false ε)).map
        (fun t : (Spin × Spin) × Bool ↦ (t.1.1, if t.2 then t.1.2 else t.1.1)) := (rfl)

instance instIsProbabilityMeasureSpinNoisePairMeasure (ε : unitInterval) :
    IsProbabilityMeasure (spinNoisePairMeasure ε) :=
  ⟨by rw [spinNoisePairMeasure_def, Measure.map_apply (measurable_of_countable _) .univ]; simp⟩

private lemma integral_spinNoisePairMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ε : unitInterval) (g : Spin × Spin → E) :
    ∫ p, g p ∂spinNoisePairMeasure ε =
      (1 - (ε : ℝ)) • ((1 / 2 : ℝ) • g (negSpin, negSpin) + (1 / 2 : ℝ) • g (posSpin, posSpin)) +
      (ε : ℝ) • ((1 / 4 : ℝ) • g (negSpin, negSpin) + (1 / 4 : ℝ) • g (negSpin, posSpin) +
        (1 / 4 : ℝ) • g (posSpin, negSpin) + (1 / 4 : ℝ) • g (posSpin, posSpin)) := by
  rw [spinNoisePairMeasure_def,
    integral_map (measurable_of_countable _).aemeasurable Integrable.of_finite.aestronglyMeasurable,
    integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, Bool.false_eq_true, ↓reduceIte]
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_spinUniformMeasure, smul_add, smul_smul]; module

/-- Real singleton mass formula for `spinNoisePairMeasure ε`. -/
theorem spinNoisePairMeasure_real_singleton (ε : unitInterval) (u v : Spin) :
    (spinNoisePairMeasure ε).real {(u, v)} =
      if u = v then (1 - (ε : ℝ) / 2) / 2 else (ε : ℝ) / 4 := by
  rw [show (spinNoisePairMeasure ε).real {(u, v)} =
    ∫ p, ({(u, v)} : Set (Spin × Spin)).indicator (fun _ ↦ (1 : ℝ)) p ∂spinNoisePairMeasure ε by
      rw [integral_indicator_const _ (measurableSet_singleton (u, v)), smul_eq_mul, mul_one],
    integral_spinNoisePairMeasure]
  rcases eq_negSpin_or_eq_posSpin u with rfl | rfl <;>
    rcases eq_negSpin_or_eq_posSpin v with rfl | rfl <;>
    simp [negSpin_ne_posSpin, posSpin_ne_negSpin, smul_eq_mul] <;> ring

private lemma map_swap_spinNoisePairMeasure (ε : unitInterval) :
    (spinNoisePairMeasure ε).map Prod.swap = spinNoisePairMeasure ε := by
  ext s hs; rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [show ((spinNoisePairMeasure ε).map Prod.swap).real s =
        ∫ p, s.indicator (fun _ ↦ (1 : ℝ)) p ∂(spinNoisePairMeasure ε).map Prod.swap by
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_one],
    show (spinNoisePairMeasure ε).real s =
        ∫ p, s.indicator (fun _ ↦ (1 : ℝ)) p ∂spinNoisePairMeasure ε by
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_one],
    integral_map measurable_swap.aemeasurable Integrable.of_finite.aestronglyMeasurable,
    integral_spinNoisePairMeasure, integral_spinNoisePairMeasure]
  simp only [Prod.swap_prod_mk, smul_eq_mul]; ring

/-- The $\varepsilon$-resampling noise coupling $\mathbf{Q}_{\iota, \varepsilon}$. -/
noncomputable def hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) :
    Measure ((ι → Spin) × (ι → Spin)) :=
  (((hypercubeUniformMeasure ι).prod (hypercubeUniformMeasure ι)).prod
    (bernoulliHomMeasure ι ε)).map (fun t ↦ (t.1.1, resampleSpinConfig t.1.1 t.1.2 t.2))

/-- Unfolding `hypercubeNoiseCoupling`. -/
theorem hypercubeNoiseCoupling_def (ι : Type*) (ε : unitInterval) : hypercubeNoiseCoupling ι ε =
    (((hypercubeUniformMeasure ι).prod (hypercubeUniformMeasure ι)).prod
      (bernoulliHomMeasure ι ε)).map (fun t ↦ (t.1.1, resampleSpinConfig t.1.1 t.1.2 t.2)) := (rfl)

private lemma measurable_noiseCouplingMap {ι : Type*} :
    Measurable (fun t : ((ι → Spin) × (ι → Spin)) × (ι → Bool) ↦
      (t.1.1, resampleSpinConfig t.1.1 t.1.2 t.2)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i ↦ ?_)
  let φ : (Spin × Spin) × Bool → Spin := fun r ↦ if r.2 then r.1.2 else r.1.1
  have hcoord : Measurable (fun t : ((ι → Spin) × (ι → Spin)) × (ι → Bool) ↦
      ((t.1.1 i, t.1.2 i), t.2 i)) :=
    (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_of_countable φ).comp hcoord

instance instIsProbabilityMeasureHypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) :
    IsProbabilityMeasure (hypercubeNoiseCoupling ι ε) :=
  ⟨by rw [hypercubeNoiseCoupling_def, Measure.map_apply measurable_noiseCouplingMap .univ]; simp⟩

private lemma infinitePi_prod_map_arrowProd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
        (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hsymm : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let Φ : ((ι → α) × (ι → β)) → ((i : s) → α × β) := fun p i ↦ (p.1 i, p.2 i)
    have hΦ : Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
        Prod.map (Finset.restrict s) (Finset.restrict s) := by ext p i <;> rfl
    have hpre : e.symm ⁻¹' ((s : Set ι).pi t) = Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) := by
      ext p; simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
    have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
        Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
      rw [hΦ, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
      exact (measurePreserving_arrowProdEquivProdArrow α β s
        (fun i : s ↦ μ i) (fun i : s ↦ ν i)).symm.map_eq
    rw [hpre, ← Measure.map_apply (by fun_prop) (.univ_pi fun i : s ↦ ht i), hmap, Measure.pi_pi]
    exact s.prod_coe_sort (fun i ↦ ((μ i).prod (ν i)) (t i))
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]; simp

private lemma hypercubeNoiseCoupling_eq_map_infinitePi (ι : Type*) (ε : unitInterval) :
    hypercubeNoiseCoupling ι ε = (Measure.infinitePi (fun _ : ι ↦ spinNoisePairMeasure ε)).map
      (MeasurableEquiv.arrowProdEquivProdArrow Spin Spin ι) := by
  let e₁ := MeasurableEquiv.arrowProdEquivProdArrow Spin Spin ι
  let e₂ := MeasurableEquiv.arrowProdEquivProdArrow (Spin × Spin) Bool ι
  let μS : ι → Measure (Spin × Spin) := fun _ ↦ spinUniformMeasure.prod spinUniformMeasure
  let μB : ι → Measure Bool := fun _ ↦ bernoulliMeasure true false ε
  have hp₁ : (hypercubeUniformMeasure ι).prod (hypercubeUniformMeasure ι) =
      (Measure.infinitePi μS).map e₁ := (infinitePi_prod_map_arrowProd _ _).symm
  have hp₂ : ((hypercubeUniformMeasure ι).prod (hypercubeUniformMeasure ι)).prod
        (bernoulliHomMeasure ι ε) = (Measure.infinitePi fun i ↦ (μS i).prod (μB i)).map
          (e₂.trans (e₁.prodCongr (MeasurableEquiv.refl (ι → Bool)))) := by
    rw [hp₁, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
    have hmp := Measure.map_prod_map (Measure.infinitePi μS) (Measure.infinitePi μB)
      e₁.measurable measurable_id; rw [Measure.map_id] at hmp
    change ((Measure.infinitePi μS).map e₁).prod (Measure.infinitePi μB) = _
    rw [hmp, ← infinitePi_prod_map_arrowProd μS μB,
      Measure.map_map (e₁.measurable.prodMap measurable_id) e₂.measurable]; rfl
  rw [hypercubeNoiseCoupling_def, hp₂,
    Measure.map_map measurable_noiseCouplingMap (MeasurableEquiv.measurable _)]
  let ψ : (Spin × Spin) × Bool → Spin × Spin := fun r ↦ (r.1.1, if r.2 then r.1.2 else r.1.1)
  have hpi := Measure.infinitePi_map_pi (fun i ↦ (μS i).prod (μB i)) (f := fun _ : ι ↦ ψ)
    (fun _ ↦ measurable_of_countable _)
  have hmψ : Measurable (fun x : ι → (Spin × Spin) × Bool ↦ fun i : ι ↦ ψ (x i)) :=
    Measurable.of_eval fun i ↦ (measurable_of_countable ψ).comp (measurable_pi_apply i)
  change _ = (Measure.infinitePi fun i ↦ ((μS i).prod (μB i)).map ψ).map e₁
  rw [← hpi, Measure.map_map e₁.measurable hmψ]; congr 1

private lemma measurable_pairEval {ι : Type*} (i : ι) :
    Measurable (fun p : (ι → Spin) × (ι → Spin) ↦ (p.1 i, p.2 i)) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

private lemma map_pair_eval_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) (i : ι) :
    (hypercubeNoiseCoupling ι ε).map (fun p ↦ (p.1 i, p.2 i)) = spinNoisePairMeasure ε := by
  rw [hypercubeNoiseCoupling_eq_map_infinitePi, Measure.map_map (measurable_pairEval i)
    (MeasurableEquiv.arrowProdEquivProdArrow Spin Spin ι).measurable]
  exact Measure.infinitePi_map_eval (fun _ : ι ↦ spinNoisePairMeasure ε) i

/-- Coordinate pairs `(p.1 i, p.2 i)` are mutually independent under `hypercubeNoiseCoupling`. -/
theorem iIndepFun_pair_eval_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) :
    iIndepFun (fun i (p : (ι → Spin) × (ι → Spin)) ↦ (p.1 i, p.2 i))
      (hypercubeNoiseCoupling ι ε) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Spin Spin ι
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pairEval]
  simp only [map_pair_eval_hypercubeNoiseCoupling]
  change (hypercubeNoiseCoupling ι ε).map e.symm = _
  rw [hypercubeNoiseCoupling_eq_map_infinitePi, Measure.map_map e.symm.measurable e.measurable]
  simp

/-- Coordinate pair `(p.1 i, p.2 i)` has law `spinNoisePairMeasure ε`. -/
theorem hasLaw_pair_eval_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) (i : ι) :
    HasLaw (fun p : (ι → Spin) × (ι → Spin) ↦ (p.1 i, p.2 i))
      (spinNoisePairMeasure ε) (hypercubeNoiseCoupling ι ε) :=
  ⟨(measurable_pairEval i).aemeasurable, map_pair_eval_hypercubeNoiseCoupling ι ε i⟩

/-- Exchangeability of `hypercubeNoiseCoupling` under `Prod.swap`. -/ @[simp]
theorem map_swap_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) :
    (hypercubeNoiseCoupling ι ε).map Prod.swap = hypercubeNoiseCoupling ι ε := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Spin Spin ι
  have hmsw : Measurable (fun z : ι → Spin × Spin ↦ fun i : ι ↦ Prod.swap (z i)) :=
    Measurable.of_eval fun i ↦ measurable_swap.comp (measurable_pi_apply i)
  rw [hypercubeNoiseCoupling_eq_map_infinitePi, Measure.map_map measurable_swap e.measurable,
    show Prod.swap ∘ (e : (ι → Spin × Spin) → (ι → Spin) × (ι → Spin)) =
      e ∘ fun z i ↦ Prod.swap (z i) by ext z i <;> rfl,
    ← Measure.map_map e.measurable hmsw, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_swap)]
  simp only [map_swap_spinNoisePairMeasure]; rfl

/-- First marginal of `hypercubeNoiseCoupling` is `hypercubeUniformMeasure`. -/ @[simp]
theorem map_fst_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) :
    (hypercubeNoiseCoupling ι ε).map Prod.fst = hypercubeUniformMeasure ι := by
  rw [hypercubeNoiseCoupling_def, Measure.map_map measurable_fst measurable_noiseCouplingMap]
  have hcomp : Prod.fst ∘ (fun t : ((ι → Spin) × (ι → Spin)) × (ι → Bool) ↦
      (t.1.1, resampleSpinConfig t.1.1 t.1.2 t.2)) = Prod.fst ∘ Prod.fst := (rfl)
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]; simp [Measure.map_fst_prod]

/-- Second marginal of `hypercubeNoiseCoupling` is `hypercubeUniformMeasure`. -/ @[simp]
theorem map_snd_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) :
    (hypercubeNoiseCoupling ι ε).map Prod.snd = hypercubeUniformMeasure ι := by
  change (hypercubeNoiseCoupling ι ε).map (Prod.fst ∘ Prod.swap) = _
  rw [← Measure.map_map measurable_fst measurable_swap, map_swap_hypercubeNoiseCoupling,
    map_fst_hypercubeNoiseCoupling]

/-- Single-coordinate flip probability equals $\varepsilon / 2$. -/ @[simp]
theorem hypercubeNoiseCoupling_real_eval_ne (ι : Type*) (ε : unitInterval) (i : ι) :
    (hypercubeNoiseCoupling ι ε).real {p | p.1 i ≠ p.2 i} = (ε : ℝ) / 2 := by
  change (hypercubeNoiseCoupling ι ε).real
    ((fun p : (ι → Spin) × (ι → Spin) ↦ (p.1 i, p.2 i)) ⁻¹' {q : Spin × Spin | q.1 ≠ q.2}) = _
  rw [← map_measureReal_apply (measurable_pairEval i) MeasurableSet.of_discrete,
    map_pair_eval_hypercubeNoiseCoupling]
  have hset : ({q : Spin × Spin | q.1 ≠ q.2} : Set (Spin × Spin)) =
      {(negSpin, posSpin)} ∪ {(posSpin, negSpin)} := by
    ext ⟨u, v⟩; rcases eq_negSpin_or_eq_posSpin u with rfl | rfl <;>
      rcases eq_negSpin_or_eq_posSpin v with rfl | rfl <;>
      simp [negSpin_ne_posSpin, posSpin_ne_negSpin]
  rw [hset, measureReal_union (Set.disjoint_singleton.mpr fun h ↦
      negSpin_ne_posSpin (Prod.mk.inj h).1) (measurableSet_singleton _),
    spinNoisePairMeasure_real_singleton, spinNoisePairMeasure_real_singleton]
  simp [negSpin_ne_posSpin, posSpin_ne_negSpin]; ring

/-- At zero noise over a countable index set, off-diagonal mass vanishes. -/ @[simp]
theorem hypercubeNoiseCoupling_zero_real_ne {ι : Type*} [Countable ι] :
    (hypercubeNoiseCoupling ι 0).real {p | p.1 ≠ p.2} = 0 := by
  rw [measureReal_eq_zero_iff, show {p : (ι → Spin) × (ι → Spin) | p.1 ≠ p.2} =
    ⋃ i : ι, {p | p.1 i ≠ p.2 i} by ext; simp [Function.ne_iff]]
  refine measure_iUnion_null fun i ↦ (measureReal_eq_zero_iff).mp ?_
  simp [hypercubeNoiseCoupling_real_eval_ne]

/-- Single-coordinate product expectation equals $1 - \varepsilon$. -/ @[simp]
theorem integral_mul_eval_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) (i : ι) :
    ∫ p, ((p.1 i : ℤ) : ℝ) * ((p.2 i : ℤ) : ℝ) ∂hypercubeNoiseCoupling ι ε = 1 - (ε : ℝ) := by
  let g : Spin × Spin → ℝ := fun q ↦ ((q.1 : ℤ) : ℝ) * ((q.2 : ℤ) : ℝ)
  change ∫ p, g (p.1 i, p.2 i) ∂hypercubeNoiseCoupling ι ε = 1 - (ε : ℝ)
  rw [← integral_map (measurable_pairEval i).aemeasurable Integrable.of_finite.aestronglyMeasurable,
    map_pair_eval_hypercubeNoiseCoupling, integral_spinNoisePairMeasure]
  simp only [g, coe_negSpin, coe_posSpin, Int.cast_neg, Int.cast_one, smul_eq_mul]; ring

/-- Single-coordinate squared difference expectation equals $2\varepsilon$. -/ @[simp]
theorem integral_sub_sq_eval_hypercubeNoiseCoupling (ι : Type*) (ε : unitInterval) (i : ι) :
    ∫ p, (((p.1 i : ℤ) : ℝ) - ((p.2 i : ℤ) : ℝ)) ^ 2 ∂hypercubeNoiseCoupling ι ε = 2 * (ε : ℝ) := by
  let g : Spin × Spin → ℝ := fun q ↦ (((q.1 : ℤ) : ℝ) - ((q.2 : ℤ) : ℝ)) ^ 2
  change ∫ p, g (p.1 i, p.2 i) ∂hypercubeNoiseCoupling ι ε = 2 * (ε : ℝ)
  rw [← integral_map (measurable_pairEval i).aemeasurable Integrable.of_finite.aestronglyMeasurable,
    map_pair_eval_hypercubeNoiseCoupling, integral_spinNoisePairMeasure]
  simp only [g, coe_negSpin, coe_posSpin, Int.cast_neg, Int.cast_one, smul_eq_mul]; ring

/-- Finite-volume union bound: off-diagonal probability is at most $|\iota|\, \varepsilon / 2$. -/
theorem hypercubeNoiseCoupling_real_ne_le {ι : Type*} [Fintype ι] (ε : unitInterval) :
    (hypercubeNoiseCoupling ι ε).real {p | p.1 ≠ p.2} ≤ (Fintype.card ι : ℝ) * (ε : ℝ) / 2 := by
  rw [show {p : (ι → Spin) × (ι → Spin) | p.1 ≠ p.2} =
    ⋃ i ∈ (Finset.univ : Finset ι), {p | p.1 i ≠ p.2 i} by ext; simp [Function.ne_iff]]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp only [hypercubeNoiseCoupling_real_eval_ne, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private noncomputable def reindexSpinMeasurableEquiv {ι κ : Type*} (e : ι ≃ κ) :
    (ι → Spin) ≃ᵐ (κ → Spin) where
  toEquiv := (reindexSpinConfig e).toEquiv
  measurable_toFun := Measurable.of_eval fun k ↦ measurable_pi_apply (e.symm k)
  measurable_invFun := Measurable.of_eval fun i ↦ measurable_pi_apply (e i)

private lemma map_reindexSpinMeasurableEquiv_hypercubeNoiseCoupling {ι κ : Type*} (e : ι ≃ κ)
    (ε : unitInterval) : (hypercubeNoiseCoupling ι ε).map
      ((reindexSpinMeasurableEquiv e).prodCongr (reindexSpinMeasurableEquiv e)) =
        hypercubeNoiseCoupling κ ε := by
  let a₁ := MeasurableEquiv.arrowProdEquivProdArrow Spin Spin ι
  let a₂ := MeasurableEquiv.arrowProdEquivProdArrow Spin Spin κ
  let E := (reindexSpinMeasurableEquiv e).prodCongr (reindexSpinMeasurableEquiv e)
  have hmr : Measurable (fun z : ι → Spin × Spin ↦ fun k : κ ↦ z (e.symm k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (e.symm k)
  rw [hypercubeNoiseCoupling_eq_map_infinitePi, hypercubeNoiseCoupling_eq_map_infinitePi,
    Measure.map_map E.measurable a₁.measurable,
    show ⇑E ∘ ⇑a₁ = ⇑a₂ ∘ fun z : ι → Spin × Spin ↦ fun k : κ ↦ z (e.symm k) from rfl,
    ← Measure.map_map a₂.measurable hmr, Measure.map_infinitePi_infinitePi_of_inj e.symm.injective]
end NoiseCoupling

/-! ### 4. Noise sensitivity, noise stability, $o(1)$-closeness, and benchmark witnesses -/

section NoiseObservables
/-- Noise correlation of $f : (\iota \to \mathrm{Spin}) \to \mathbb{R}$ at rate $\varepsilon$. -/
noncomputable def noiseCorr {ι : Type*} (f : (ι → Spin) → ℝ) (ε : unitInterval) : ℝ :=
  pearsonCorr (fun p ↦ f p.1) (fun p ↦ f p.2) (hypercubeNoiseCoupling ι ε)

/-- Unfolding `noiseCorr`. -/ theorem noiseCorr_def {ι : Type*} (f : (ι → Spin) → ℝ)
    (ε : unitInterval) :
    noiseCorr f ε = pearsonCorr (fun p ↦ f p.1) (fun p ↦ f p.2) (hypercubeNoiseCoupling ι ε) :=
  (rfl)

private lemma noiseCorr_eq_of_memLp {ι : Type*} {f : (ι → Spin) → ℝ}
    (hf : MemLp f 2 (hypercubeUniformMeasure ι))
    (hvar : 0 < Var[f; hypercubeUniformMeasure ι]) (ε : unitInterval) :
    noiseCorr f ε = ((∫ p, f p.1 * f p.2 ∂hypercubeNoiseCoupling ι ε) -
      (∫ ω, f ω ∂hypercubeUniformMeasure ι) ^ 2) / Var[f; hypercubeUniformMeasure ι] := by
  have hmp₁ : MeasurePreserving Prod.fst (hypercubeNoiseCoupling ι ε)
      (hypercubeUniformMeasure ι) := ⟨measurable_fst, map_fst_hypercubeNoiseCoupling ι ε⟩
  have hmp₂ : MeasurePreserving Prod.snd (hypercubeNoiseCoupling ι ε)
      (hypercubeUniformMeasure ι) := ⟨measurable_snd, map_snd_hypercubeNoiseCoupling ι ε⟩
  have hLp₁ : MemLp (fun p : (ι → Spin) × (ι → Spin) ↦ f p.1) 2 (hypercubeNoiseCoupling ι ε) :=
    hf.comp_measurePreserving hmp₁
  have hLp₂ : MemLp (fun p : (ι → Spin) × (ι → Spin) ↦ f p.2) 2 (hypercubeNoiseCoupling ι ε) :=
    hf.comp_measurePreserving hmp₂
  have hf_ae := (hf.integrable one_le_two).aestronglyMeasurable
  have hi₁ : ∫ p, f p.1 ∂hypercubeNoiseCoupling ι ε = ∫ ω, f ω ∂hypercubeUniformMeasure ι := by
    rw [← map_fst_hypercubeNoiseCoupling ι ε, integral_map measurable_fst.aemeasurable
      (by rwa [map_fst_hypercubeNoiseCoupling])]
  have hi₂ : ∫ p, f p.2 ∂hypercubeNoiseCoupling ι ε = ∫ ω, f ω ∂hypercubeUniformMeasure ι := by
    rw [← map_snd_hypercubeNoiseCoupling ι ε, integral_map measurable_snd.aemeasurable
      (by rwa [map_snd_hypercubeNoiseCoupling])]
  rw [noiseCorr_def, pearsonCorr_def, covariance_eq_sub hLp₁ hLp₂,
    hmp₁.variance_fun_comp hf.aemeasurable, hmp₂.variance_fun_comp hf.aemeasurable,
    hi₁, hi₂, Real.mul_self_sqrt hvar.le, sq]; rfl

/-- Equal-marginal formula for `noiseCorr` when `0 < Var[f; hypercubeUniformMeasure ι]`. -/
theorem noiseCorr_eq_of_variance_pos {ι : Type*} [Finite ι] {f : (ι → Spin) → ℝ}
    (hvar : 0 < Var[f; hypercubeUniformMeasure ι]) (ε : unitInterval) :
    noiseCorr f ε = ((∫ p, f p.1 * f p.2 ∂hypercubeNoiseCoupling ι ε) -
      (∫ ω, f ω ∂hypercubeUniformMeasure ι) ^ 2) / Var[f; hypercubeUniformMeasure ι] :=
  noiseCorr_eq_of_memLp MemLp.of_discrete hvar ε

private lemma pearsonCorr_map_measurableEquiv {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (E : Ω ≃ᵐ Ω') (μ : Measure Ω) (X Y : Ω' → ℝ) :
    pearsonCorr X Y (μ.map E) = pearsonCorr (X ∘ E) (Y ∘ E) μ := by
  simp_rw [pearsonCorr_def, covariance, variance, evariance, lintegral_map_equiv,
    integral_map_equiv, Function.comp_apply]

/-- Reindexing along `e : ι ≃ κ` leaves `noiseCorr` invariant. -/ @[simp]
theorem noiseCorr_comp_reindexSpinConfig_symm {ι κ : Type*} (e : ι ≃ κ)
    (f : (ι → Spin) → ℝ) (ε : unitInterval) :
    noiseCorr (f ∘ (reindexSpinConfig e).symm) ε = noiseCorr f ε := by
  rw [noiseCorr_def, noiseCorr_def, ← map_reindexSpinMeasurableEquiv_hypercubeNoiseCoupling e ε,
    pearsonCorr_map_measurableEquiv]
  congr 1 <;> ext p <;> exact congrArg f (OrderIso.symm_apply_apply (reindexSpinConfig e) _)

/-- Noise disagreement probability $\mathbb{P}[f(\omega) \ne f(N_\varepsilon(\omega))]$. -/
noncomputable def noiseDisagreeProb {ι α : Type*} (f : (ι → Spin) → α) (ε : unitInterval) : ℝ :=
  (hypercubeNoiseCoupling ι ε).real {p | f p.1 ≠ f p.2}

/-- Unfolding `noiseDisagreeProb`. -/
theorem noiseDisagreeProb_def {ι α : Type*} (f : (ι → Spin) → α) (ε : unitInterval) :
    noiseDisagreeProb f ε = (hypercubeNoiseCoupling ι ε).real {p | f p.1 ≠ f p.2} := (rfl)

/-- Nonnegativity of `noiseDisagreeProb`. -/
theorem noiseDisagreeProb_nonneg {ι α : Type*} (f : (ι → Spin) → α) (ε : unitInterval) :
    0 ≤ noiseDisagreeProb f ε := measureReal_nonneg

/-- Upper bound `1` on `noiseDisagreeProb`. -/
theorem noiseDisagreeProb_le_one {ι α : Type*} (f : (ι → Spin) → α) (ε : unitInterval) :
    noiseDisagreeProb f ε ≤ 1 := measureReal_le_one

/-- Over a finite index set, `noiseDisagreeProb f 0 = 0` for any function `f`. -/ @[simp]
theorem noiseDisagreeProb_zero {ι α : Type*} [Finite ι] (f : (ι → Spin) → α) :
    noiseDisagreeProb f 0 = 0 := by
  have hsub : {p : (ι → Spin) × (ι → Spin) | f p.1 ≠ f p.2} ⊆ {p | p.1 ≠ p.2} :=
    fun _ hp heq ↦ hp (congrArg f heq)
  exact le_antisymm ((measureReal_mono hsub).trans_eq hypercubeNoiseCoupling_zero_real_ne)
    (noiseDisagreeProb_nonneg f 0)

/-- Reindexing along `e : ι ≃ κ` leaves `noiseDisagreeProb` invariant. -/ @[simp]
theorem noiseDisagreeProb_comp_reindexSpinConfig_symm {ι κ α : Type*} (e : ι ≃ κ)
    (f : (ι → Spin) → α) (ε : unitInterval) :
    noiseDisagreeProb (f ∘ (reindexSpinConfig e).symm) ε = noiseDisagreeProb f ε := by
  rw [noiseDisagreeProb_def, noiseDisagreeProb_def,
    ← map_reindexSpinMeasurableEquiv_hypercubeNoiseCoupling e ε, measureReal_def, measureReal_def,
    MeasurableEquiv.map_apply]; congr 2; ext p
  have h1 := congrArg f (OrderIso.symm_apply_apply (reindexSpinConfig e) p.1)
  have h2 := congrArg f (OrderIso.symm_apply_apply (reindexSpinConfig e) p.2)
  exact not_iff_not.mpr ⟨fun h ↦ h1.symm.trans (h.trans h2), fun h ↦ h1.trans (h.trans h2.symm)⟩

private lemma noiseDisagreeProb_le_add_two_mul {ι α : Type*} [Finite ι]
    (f g : (ι → Spin) → α) (ε : unitInterval) : noiseDisagreeProb g ε ≤
      noiseDisagreeProb f ε + 2 * (hypercubeUniformMeasure ι).real {ω | f ω ≠ g ω} := by
  have hsub : {p : (ι → Spin) × (ι → Spin) | g p.1 ≠ g p.2} ⊆
      {p | f p.1 ≠ f p.2} ∪ ({p | f p.1 ≠ g p.1} ∪ {p | f p.2 ≠ g p.2}) := by
    intro p hp; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at hnot
    exact hp (hnot.2.1.symm.trans (hnot.1.trans hnot.2.2))
  have hm : MeasurableSet {ω : ι → Spin | f ω ≠ g ω} :=
    Set.Countable.measurableSet (Set.to_countable _)
  have h1 : (hypercubeNoiseCoupling ι ε).real {p | f p.1 ≠ g p.1} =
      (hypercubeUniformMeasure ι).real {ω | f ω ≠ g ω} := by
    rw [← map_fst_hypercubeNoiseCoupling ι ε, map_measureReal_apply measurable_fst hm]; rfl
  have h2 : (hypercubeNoiseCoupling ι ε).real {p | f p.2 ≠ g p.2} =
      (hypercubeUniformMeasure ι).real {ω | f ω ≠ g ω} := by
    rw [← map_snd_hypercubeNoiseCoupling ι ε, map_measureReal_apply measurable_snd hm]; rfl
  have hm_le := measureReal_mono (μ := hypercubeNoiseCoupling ι ε) hsub
  have hu1 := measureReal_union_le (μ := hypercubeNoiseCoupling ι ε) {p | f p.1 ≠ f p.2}
    ({p | f p.1 ≠ g p.1} ∪ {p | f p.2 ≠ g p.2})
  have hu2 := measureReal_union_le (μ := hypercubeNoiseCoupling ι ε) {p | f p.1 ≠ g p.1}
    {p | f p.2 ≠ g p.2}; rw [noiseDisagreeProb_def, noiseDisagreeProb_def]; linarith

private lemma integral_mul_spin_hypercubeNoiseCoupling {ι : Type*} [Finite ι]
    (f : (ι → Spin) → Spin) (ε : unitInterval) :
    ∫ p, ((f p.1 : ℤ) : ℝ) * ((f p.2 : ℤ) : ℝ) ∂hypercubeNoiseCoupling ι ε =
      1 - 2 * noiseDisagreeProb f ε := by
  let S : Set ((ι → Spin) × (ι → Spin)) := {p | f p.1 ≠ f p.2}
  have hS : MeasurableSet S := Set.Countable.measurableSet (Set.to_countable _)
  have hpt : (fun p : (ι → Spin) × (ι → Spin) ↦ ((f p.1 : ℤ) : ℝ) * ((f p.2 : ℤ) : ℝ)) =
      fun p ↦ (1 : ℝ) - 2 * S.indicator (fun _ ↦ (1 : ℝ)) p := by
    ext p; rcases eq_negSpin_or_eq_posSpin (f p.1) with h1 | h1 <;>
      rcases eq_negSpin_or_eq_posSpin (f p.2) with h2 | h2 <;>
      simp [S, h1, h2, negSpin_ne_posSpin, posSpin_ne_negSpin] <;> norm_num
  rw [hpt, integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
    integral_const_mul, integral_indicator_const _ hS]; simp [noiseDisagreeProb_def, S]
end NoiseObservables

section SeqAndWitnesses
variable {ι : ℕ → Type*} {α : Type*}
/-- Asymptotic **noise sensitivity** of a sequence of real observables $f_n$. -/
def IsNoiseSensitiveSeq (f : ∀ n, (ι n → Spin) → ℝ) : Prop :=
  ∀ ε : unitInterval, 0 < (ε : ℝ) → Filter.Tendsto (fun n ↦ noiseCorr (f n) ε) Filter.atTop (nhds 0)

/-- Unfolding `IsNoiseSensitiveSeq`. -/
theorem isNoiseSensitiveSeq_def (f : ∀ n, (ι n → Spin) → ℝ) :
    IsNoiseSensitiveSeq f = (∀ ε : unitInterval, 0 < (ε : ℝ) →
      Filter.Tendsto (fun n ↦ noiseCorr (f n) ε) Filter.atTop (nhds 0)) := (rfl)

/-- Asymptotic **noise stability** of a sequence $f_n : (\iota_n \to \mathrm{Spin}) \to \alpha$. -/
def IsNoiseStableSeq (f : ∀ n, (ι n → Spin) → α) : Prop :=
  Filter.Tendsto (fun ε : unitInterval ↦ ⨆ n : ℕ, noiseDisagreeProb (f n) ε)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Unfolding `IsNoiseStableSeq`. -/ theorem isNoiseStableSeq_def (f : ∀ n, (ι n → Spin) → α) :
    IsNoiseStableSeq f = Filter.Tendsto (fun ε : unitInterval ↦ ⨆ n : ℕ, noiseDisagreeProb (f n) ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (rfl)

private lemma bddAbove_range_noiseDisagreeProb (f : ∀ n, (ι n → Spin) → α) (ε : unitInterval) :
    BddAbove (Set.range fun n : ℕ ↦ noiseDisagreeProb (f n) ε) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact noiseDisagreeProb_le_one (f n) ε⟩

/-- Explicit $(\eta, \delta)$ characterization of `IsNoiseStableSeq`. -/
theorem isNoiseStableSeq_iff_forall_pos {f : ∀ n, (ι n → Spin) → α} :
    IsNoiseStableSeq f ↔ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : unitInterval, 0 < (ε : ℝ) → (ε : ℝ) < δ → ∀ n : ℕ, noiseDisagreeProb (f n) ε ≤ η := by
  rw [isNoiseStableSeq_def, Metric.tendsto_nhdsWithin_nhds]
  refine ⟨fun h η hη ↦ ?_, fun h η hη ↦ ?_⟩
  · obtain ⟨δ, hδ, hbound⟩ := h η hη; refine ⟨δ, hδ, fun ε hε0 hεδ n ↦ ?_⟩
    have hlt := hbound (show (0 : unitInterval) < ε from hε0)
      (by simpa [Subtype.dist_eq, abs_of_nonneg ε.2.1] using hεδ)
    have hnn : 0 ≤ ⨆ m : ℕ, noiseDisagreeProb (f m) ε :=
      (noiseDisagreeProb_nonneg (f 0) ε).trans (le_ciSup (bddAbove_range_noiseDisagreeProb f ε) 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
    exact (le_ciSup (bddAbove_range_noiseDisagreeProb f ε) n).trans hlt.le
  · obtain ⟨δ, hδ, hbound⟩ := h (η / 2) (half_pos hη); refine ⟨δ, hδ, fun {ε} hε0 hdist ↦ ?_⟩
    have hεδ : (ε : ℝ) < δ := by simpa [Subtype.dist_eq, abs_of_nonneg ε.2.1] using hdist
    have hnn : 0 ≤ ⨆ m : ℕ, noiseDisagreeProb (f m) ε :=
      (noiseDisagreeProb_nonneg (f 0) ε).trans (le_ciSup (bddAbove_range_noiseDisagreeProb f ε) 0)
    have hle : (⨆ m : ℕ, noiseDisagreeProb (f m) ε) ≤ η / 2 := ciSup_le fun n ↦ hbound ε hε0 hεδ n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-- Asymptotic **$o(1)$-closeness** of two sequences $f_n, g_n$. -/
def IsOOneCloseSeq (f g : ∀ n, (ι n → Spin) → α) : Prop :=
  Filter.Tendsto (fun n ↦ (hypercubeUniformMeasure (ι n)).real {ω | f n ω ≠ g n ω})
    Filter.atTop (nhds 0)

/-- Unfolding `IsOOneCloseSeq`. -/ theorem isOOneCloseSeq_def (f g : ∀ n, (ι n → Spin) → α) :
    IsOOneCloseSeq f g =
      Filter.Tendsto (fun n ↦ (hypercubeUniformMeasure (ι n)).real {ω | f n ω ≠ g n ω})
        Filter.atTop (nhds 0) := (rfl)

/-- Reflexivity of `IsOOneCloseSeq`. -/ theorem IsOOneCloseSeq.refl (f : ∀ n, (ι n → Spin) → α) :
    IsOOneCloseSeq f f := by simp [isOOneCloseSeq_def]

/-- Symmetry of `IsOOneCloseSeq`. -/ theorem IsOOneCloseSeq.symm {f g : ∀ n, (ι n → Spin) → α}
    (h : IsOOneCloseSeq f g) : IsOOneCloseSeq g f := by
  simpa only [isOOneCloseSeq_def, ne_comm] using h

/-- Transitivity of `IsOOneCloseSeq`. -/
theorem IsOOneCloseSeq.trans {f g h : ∀ n, (ι n → Spin) → α} (hfg : IsOOneCloseSeq f g)
    (hgh : IsOOneCloseSeq g h) : IsOOneCloseSeq f h := by
  rw [isOOneCloseSeq_def]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hfg.add hgh) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub : {ω : ι n → Spin | f n ω ≠ h n ω} ⊆ {ω | f n ω ≠ g n ω} ∪ {ω | g n ω ≠ h n ω} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at hnot
    exact hω (hnot.1.trans hnot.2)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Perturbation invariance of noise stability** under $o(1)$-closeness over finite index sets. -/
theorem IsNoiseStableSeq.of_isOOneCloseSeq [∀ n, Finite (ι n)] {f g : ∀ n, (ι n → Spin) → α}
    (hf : IsNoiseStableSeq f) (hfg : IsOOneCloseSeq f g) : IsNoiseStableSeq g := by
  let _ : ∀ n, Fintype (ι n) := fun n ↦ Fintype.ofFinite (ι n)
  rw [isNoiseStableSeq_iff_forall_pos] at hf ⊢; intro η hη
  obtain ⟨δ₁, hδ₁, hf_bound⟩ := hf (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfg) (η / 4) (by linarith)
  let M : ℕ := (Finset.range N).sup fun n ↦ Fintype.card (ι n)
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine ⟨min δ₁ (2 * η / ((M : ℝ) + 1)), lt_min hδ₁ (div_pos (by linarith) hM_pos),
    fun ε hε0 hεδ n ↦ ?_⟩; by_cases hn : N ≤ n
  · have hpn := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hpn
    have hstep := noiseDisagreeProb_le_add_two_mul (f n) (g n) ε
    have hf_le := hf_bound ε hε0 (hεδ.trans_le (min_le_left _ _)) n; linarith
  · have hcard : (Fintype.card (ι n) : ℝ) ≤ M := Nat.cast_le.mpr
      (Finset.le_sup (f := fun k ↦ Fintype.card (ι k)) (Finset.mem_range.mpr (lt_of_not_ge hn)))
    have hε_le : (ε : ℝ) ≤ 2 * η / ((M : ℝ) + 1) := (hεδ.trans_le (min_le_right _ _)).le
    have hsub : {p : (ι n → Spin) × (ι n → Spin) | g n p.1 ≠ g n p.2} ⊆ {p | p.1 ≠ p.2} :=
      fun _ hp heq ↦ hp (congrArg (g n) heq)
    calc noiseDisagreeProb (g n) ε ≤ (Fintype.card (ι n) : ℝ) * (ε : ℝ) / 2 :=
          (measureReal_mono hsub).trans (hypercubeNoiseCoupling_real_ne_le ε)
      _ ≤ (M : ℝ) * (2 * η / ((M : ℝ) + 1)) / 2 := by gcongr
      _ = η * ((M : ℝ) / ((M : ℝ) + 1)) := by ring
      _ ≤ η * 1 := by gcongr; rw [div_le_one hM_pos]; linarith
      _ = η := mul_one η

/-- Noise stability is invariant under $o(1)$-closeness over finite coordinate sets. -/
theorem isNoiseStableSeq_congr [∀ n, Finite (ι n)] {f g : ∀ n, (ι n → Spin) → α}
    (hfg : IsOOneCloseSeq f g) : IsNoiseStableSeq f ↔ IsNoiseStableSeq g :=
  ⟨fun hf ↦ hf.of_isOOneCloseSeq hfg, fun hg ↦ hg.of_isOOneCloseSeq hfg.symm⟩

/-- Constant sequences are noise stable. -/ theorem isNoiseStableSeq_const (c : ℕ → α) :
    IsNoiseStableSeq (fun n (_ : ι n → Spin) ↦ c n) := by
  rw [isNoiseStableSeq_iff_forall_pos]
  exact fun η hη ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp [noiseDisagreeProb_def, hη.le]⟩

/-- Constant real sequences are trivially noise sensitive under zero variance. -/
theorem isNoiseSensitiveSeq_const (c : ℕ → ℝ) :
    IsNoiseSensitiveSeq (fun n (_ : ι n → Spin) ↦ c n) := by intro _ _; simp [noiseCorr_def]
end SeqAndWitnesses

section BenchmarkWitnesses
/-- Dictatorship $d_{i_0}(\omega) = \omega_{i_0}$. -/
def spinDictator {ι : Type*} (i₀ : ι) (ω : ι → Spin) : Spin := ω i₀

/-- Unfolding `spinDictator`. -/ theorem spinDictator_def {ι : Type*} (i₀ : ι) (ω : ι → Spin) :
    spinDictator i₀ ω = ω i₀ := (rfl)

/-- Evaluation of `spinDictator`. -/ @[simp, grind =]
theorem spinDictator_apply {ι : Type*} (i₀ : ι) (ω : ι → Spin) : spinDictator i₀ ω = ω i₀ := (rfl)

/-- Noise disagreement probability of a dictatorship equals $\varepsilon / 2$. -/ @[simp]
theorem noiseDisagreeProb_spinDictator {ι : Type*} (i₀ : ι) (ε : unitInterval) :
    noiseDisagreeProb (spinDictator i₀) ε = (ε : ℝ) / 2 :=
  hypercubeNoiseCoupling_real_eval_ne ι ε i₀

/-- Noise correlation of a real-coerced dictatorship equals $1 - \varepsilon$. -/
theorem noiseCorr_spinDictator {ι : Type*} (i₀ : ι) (ε : unitInterval) :
    noiseCorr (fun ω : ι → Spin ↦ ((spinDictator i₀ ω : ℤ) : ℝ)) ε = 1 - (ε : ℝ) := by
  have hLp : MemLp (fun ω : ι → Spin ↦ ((ω i₀ : ℤ) : ℝ)) 2 (hypercubeUniformMeasure ι) := by
    refine MemLp.of_bound (((measurable_of_countable (fun s : Spin ↦ ((s : ℤ) : ℝ))).comp
      (measurable_pi_apply i₀)).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    rcases eq_negSpin_or_eq_posSpin (ω i₀) with h | h <;> simp [h]
  have hv : 0 < Var[fun ω : ι → Spin ↦ ((ω i₀ : ℤ) : ℝ); hypercubeUniformMeasure ι] := by
    rw [variance_eval_hypercubeUniformMeasure]; exact zero_lt_one
  simp only [spinDictator_apply]; rw [noiseCorr_eq_of_memLp hLp hv ε,
    integral_mul_eval_hypercubeNoiseCoupling, integral_eval_hypercubeUniformMeasure,
    variance_eval_hypercubeUniformMeasure]; ring

/-- Dictatorships are noise stable. -/ theorem isNoiseStableSeq_spinDictator {ι : ℕ → Type*}
    (i₀ : ∀ n, ι n) : IsNoiseStableSeq (fun n ↦ spinDictator (i₀ n)) := by
  rw [isNoiseStableSeq_iff_forall_pos]; refine fun η hη ↦ ⟨2 * η, by linarith, fun ε _ hεδ _ ↦ ?_⟩
  rw [noiseDisagreeProb_spinDictator]; linarith

/-- Dictatorships are not noise sensitive. -/
theorem not_isNoiseSensitiveSeq_spinDictator {ι : ℕ → Type*} (i₀ : ∀ n, ι n) :
    ¬ IsNoiseSensitiveSeq (fun n ω ↦ ((spinDictator (i₀ n) ω : ℤ) : ℝ)) := by
  intro hsens; let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have htend := hsens half (by norm_num [half]); simp only [noiseCorr_spinDictator, half] at htend
  have heq := tendsto_nhds_unique htend
    (show Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ) - 1 / 2) Filter.atTop (nhds (1 / 2)) by norm_num)
  norm_num at heq

/-- Parity $\chi_n(\omega) = \prod_i \omega_i$. -/
def spinParity (n : ℕ) (ω : Fin (n + 1) → Spin) : Spin := ∏ i : Fin (n + 1), ω i

/-- Unfolding `spinParity`. -/ theorem spinParity_def (n : ℕ) (ω : Fin (n + 1) → Spin) :
    spinParity n ω = ∏ i : Fin (n + 1), ω i := (rfl)

/-- Transitivity of `spinParity n`. -/ theorem isCoordTransitive_spinParity (n : ℕ) :
    IsCoordTransitive (spinParity n) := by
  rw [isCoordTransitive_iff]; intro i j
  refine ⟨Equiv.swap i j, mem_coordAutGroup_iff.mpr fun ω ↦ ?_, Equiv.swap_apply_left i j⟩
  simp only [spinParity_def, permSpinConfig_apply]; exact Equiv.prod_comp (Equiv.swap i j)⁻¹ ω

private lemma real_coe_spinParity (n : ℕ) (ω : Fin (n + 1) → Spin) :
    ((spinParity n ω : ℤ) : ℝ) = ∏ i : Fin (n + 1), ((ω i : ℤ) : ℝ) := by
  rw [spinParity_def, coe_prod_spin]; push_cast; rfl

private lemma integral_spinParity (n : ℕ) :
    ∫ ω, ((spinParity n ω : ℤ) : ℝ) ∂hypercubeUniformMeasure (Fin (n + 1)) = 0 := by
  simp_rw [real_coe_spinParity]
  rw [(iIndepFun_eval_hypercubeUniformMeasure (Fin (n + 1))).integral_fun_prod_comp
    (f := fun _ (s : Spin) ↦ ((s : ℤ) : ℝ)) (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun _ ↦ Integrable.of_finite.aestronglyMeasurable)]
  simp [integral_eval_hypercubeUniformMeasure]

private lemma variance_spinParity (n : ℕ) :
    Var[fun ω ↦ ((spinParity n ω : ℤ) : ℝ); hypercubeUniformMeasure (Fin (n + 1))] = 1 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_spinParity]; simp [real_coe_spin_sq]

private lemma integral_mul_spinParity (n : ℕ) (ε : unitInterval) :
    ∫ p, ((spinParity n p.1 : ℤ) : ℝ) * ((spinParity n p.2 : ℤ) : ℝ)
      ∂hypercubeNoiseCoupling (Fin (n + 1)) ε = (1 - (ε : ℝ)) ^ (n + 1) := by
  simp_rw [show ∀ p : (Fin (n + 1) → Spin) × (Fin (n + 1) → Spin),
    ((spinParity n p.1 : ℤ) : ℝ) * ((spinParity n p.2 : ℤ) : ℝ) =
      ∏ i : Fin (n + 1), (((p.1 i : ℤ) : ℝ) * ((p.2 i : ℤ) : ℝ)) from fun p ↦ by
        rw [real_coe_spinParity, real_coe_spinParity, ← Finset.prod_mul_distrib]]
  rw [(iIndepFun_pair_eval_hypercubeNoiseCoupling (Fin (n + 1)) ε).integral_fun_prod_comp
    (f := fun _ (q : Spin × Spin) ↦ ((q.1 : ℤ) : ℝ) * ((q.2 : ℤ) : ℝ))
    (fun i ↦ (measurable_pairEval i).aemeasurable)
    (fun _ ↦ Integrable.of_finite.aestronglyMeasurable)]
  simp [integral_mul_eval_hypercubeNoiseCoupling]

/-- Noise correlation of `spinParity n` equals $(1 - \varepsilon)^{n + 1}$. -/
theorem noiseCorr_spinParity (n : ℕ) (ε : unitInterval) :
    noiseCorr (fun ω ↦ ((spinParity n ω : ℤ) : ℝ)) ε = (1 - (ε : ℝ)) ^ (n + 1) := by
  have hv : 0 < Var[fun ω ↦ ((spinParity n ω : ℤ) : ℝ);
      hypercubeUniformMeasure (Fin (n + 1))] := by rw [variance_spinParity]; exact zero_lt_one
  rw [noiseCorr_eq_of_variance_pos hv ε, integral_mul_spinParity, integral_spinParity,
    variance_spinParity]; ring

/-- Noise disagreement probability of `spinParity n` is $(1 - (1 - \varepsilon)^{n + 1}) / 2$. -/
theorem noiseDisagreeProb_spinParity (n : ℕ) (ε : unitInterval) :
    noiseDisagreeProb (spinParity n) ε = (1 - (1 - (ε : ℝ)) ^ (n + 1)) / 2 := by
  have h := integral_mul_spin_hypercubeNoiseCoupling (spinParity n) ε
  rw [integral_mul_spinParity] at h; linarith

/-- Parity is noise sensitive. -/ theorem isNoiseSensitiveSeq_spinParity :
    IsNoiseSensitiveSeq (fun n ω ↦ ((spinParity n ω : ℤ) : ℝ)) := by
  intro ε hε; simp_rw [noiseCorr_spinParity]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ε.2.2)
    (sub_lt_self 1 hε)).comp (tendsto_add_atTop_nat 1)

/-- Parity is not noise stable. -/
theorem not_isNoiseStableSeq_spinParity : ¬ IsNoiseStableSeq spinParity := by
  intro hstab; rw [isNoiseStableSeq_iff_forall_pos] at hstab
  obtain ⟨δ, hδ, hbound⟩ := hstab (1 / 4) (by norm_num)
  have hε₀ : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  let ε : unitInterval := ⟨min (δ / 2) (1 / 2), hε₀.le, (min_le_right _ _).trans (by norm_num)⟩
  have hεδ : (ε : ℝ) < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hle : ∀ n : ℕ, (1 : ℝ) / 2 ≤ (1 - (ε : ℝ)) ^ (n + 1) := fun n ↦ by
    have hn := hbound ε hε₀ hεδ n; rw [noiseDisagreeProb_spinParity] at hn; linarith
  have hbad := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ε.2.2)
    (sub_lt_self 1 hε₀)).comp (tendsto_add_atTop_nat 1)) hle
  norm_num at hbad
end BenchmarkWitnesses
end PaperLib.ProbabilityTheory
