module

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Undecidability
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.MaxCapacity
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Semialgebraicity of Arbitrarily Varying Channel Denial-of-Service Sets

Semialgebraicity (`TauCeti.IsSemialgebraic`) of the coordinate sets representing finite-alphabet
arbitrarily varying channels (AVCs) $W : X \times S \to \mathrm{PMF}\,Y$ susceptible to
Denial-of-Service (DoS) attacks under partial and full jammer knowledge, with and without state and
input cost constraints, via real quantifier elimination (`TauCeti.HasSemialgebraicProjections ℝ`):

- `avcToVec` identifies `AVC X Y S` with the semialgebraic simplex `avcSimplex X Y S`
  (`avcSimplexEquiv`), and `symmPoly` vanishes at `(avcToVec W, U)` iff `U ∈ symmetrizerSet W`.
- Existential elimination gives semialgebraicity of `avcPartialDoSVecSet`, `avcNoPartialDoSVecSet`,
  and—using two independent kernel families `U₁, U₂ : X × X → PMF S` via `fullSymmPoly`—of
  `avcFullDoSVecSet` (equivalently `avcMaxCapacity W = 0` for nonempty `S`) and its complements.
- Compactness of `symmetrizerSet W` and the admissible input simplex yields attainment of
  `symmThreshold l P W : EReal`, a supremum characterization of `avcConstrainedPartialDoSSet`, and
  semialgebraicity of all state- and input-constrained DoS channel sets.
- `asymmetricInterBoolAVC` on `Bool` is symmetrizable with `avcMaxCapacity = 0` yet admits no
  single shared kernel `u : Bool × Bool → PMF Bool` equalizing `avgChannel W (u (x₁, x₂)) x₁` and
  `avgChannel W (u (x₁, x₂)) x₂`, demonstrating two-kernel necessity.

## Main declarations

- Simplices & polynomials: `avcSimplex`, `avcSimplexEquiv`, `range_avcToVec`,
  `isSemialgebraic_avcSimplex`, `symmKernelSimplex`, `isSemialgebraic_symmKernelSimplex`,
  `symmPoly`, `eval_symmPoly_eq_zero_iff`, `fullSymmPairSet`, `fullSymmPoly`.
- Unconstrained DoS sets: `avcPartialDoSVecSet`, `avcNoPartialDoSVecSet`,
  `avcPartialDoSVecSet_eq_exists`, `isSemialgebraic_avcPartialDoSVecSet`,
  `isSemialgebraic_avcNoPartialDoSVecSet`, `isSemialgebraic_compl_avcPartialDoSVecSet`,
  `avcFullDoSVecSet`, `avcNoFullDoSVecSet`, `avcFullDoSVecSet_eq_maxCapacity_zero`,
  `isSemialgebraic_avcFullDoSVecSet`, `isSemialgebraic_avcNoFullDoSVecSet`,
  `isSemialgebraic_compl_avcFullDoSVecSet`.
- State-constrained thresholds & sets: `symmStateCost`, `symmThreshold`,
  `exists_isLeast_symmStateCost_of_isSymmetrizable`, `symmThreshold_lt_iff`,
  `symmThreshold_le_iff`, `le_symmThreshold_iff`, `lt_symmThreshold_iff`, `avcStateSymmLtVecSet`,
  `avcStateSymmLeVecSet`, `avcStateSymmGeVecSet`, `avcStateSymmGtVecSet`, and their
  `isSemialgebraic_*` theorems.
- Input- and state-constrained sets: `inputExpectedCost`, `avcConstrainedPartialDoSSet`,
  `mem_avcConstrainedPartialDoSSet_iff_sSup_lt`, `isSemialgebraic_avcConstrainedPartialDoSVecSet`,
  `fullSymmPairCost`, `fullSymmThreshold`, `fullSymmThreshold_lt_iff`, `avcConstrainedFullDoSSet`,
  `avcConstrainedFullDoSSet_eq_fullDoS_of_inactive`, `isSemialgebraic_avcConstrainedFullDoSVecSet`.
- Witnesses: `asymmetricInterBoolAVC`, `asymmetricInterBoolAVC_mem_avcFullDoSVecSet`,
  `avcMaxCapacity_asymmetricInterBoolAVC`, `asymmetricInterBoolAVC_not_single_kernel`,
  `exists_bool_avc_semialgebraic_separation`, `exists_fin3_avc_fullDoS_not_partialDoS`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Set InformationTheory

namespace PaperLib.InformationTheory

/-! ### Channel and strategy simplices and symmetrization polynomial -/

section ChannelAndStrategySimplices

variable {X Y S : Type*}

private def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ ∑ a : α, p a = 1}

private lemma isCompact_probSimplex (α : Type*) [Fintype α] : IsCompact (probSimplex α) :=
  (isCompact_Icc (a := (0 : α → ℝ)) (b := 1)).of_isClosed_subset
    ((show probSimplex α = (⋂ a : α, {p : α → ℝ | 0 ≤ p a}) ∩ {p : α → ℝ | ∑ a : α, p a = 1} by
      ext p; simp [probSimplex]) ▸
      (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_eq (by fun_prop) continuous_const))
    fun p ⟨h0, h1⟩ ↦
      ⟨h0, fun a ↦ (Finset.single_le_sum (fun a' _ ↦ h0 a') (Finset.mem_univ a)).trans_eq h1⟩

private def pmfToVec {α : Type*} (P : PMF α) : α → ℝ := fun a ↦ (P a).toReal

private lemma pmfToVec_mem_probSimplex {α : Type*} [Fintype α] (P : PMF α) :
    pmfToVec P ∈ probSimplex α := ⟨fun _ ↦ ENNReal.toReal_nonneg, P.sum_toReal_eq_one⟩

private def vecToPMF {α : Type*} [Fintype α] {p : α → ℝ} (hp : p ∈ probSimplex α) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp.1 a), hp.2, ENNReal.ofReal_one])

private lemma vecToPMF_apply_toReal {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : p ∈ probSimplex α) (a : α) : (vecToPMF hp a).toReal = p a := by
  simp [vecToPMF, ENNReal.toReal_ofReal (hp.1 a)]

private lemma sum3_sq_sub_eq_zero_iff [Fintype X] [Fintype Y] (f g : X → X → Y → ℝ) :
    (∑ x₁ : X, ∑ x₂ : X, ∑ y : Y, (f x₁ x₂ y - g x₁ x₂ y) ^ 2) = 0 ↔
      ∀ x₁ x₂ y, f x₁ x₂ y = g x₁ x₂ y := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mem_univ, forall_const,
    sq_eq_zero_iff, sub_eq_zero]

/-- Product of probability simplices $\Delta(S)^X \subseteq \mathbb{R}^{X \times S}$ parametrizing
stochastic kernels `U : X → PMF S`. -/
def symmKernelSimplex (X S : Type*) [Fintype S] : Set (X × S → ℝ) :=
  {u | (∀ x s, 0 ≤ u (x, s)) ∧ ∀ x, ∑ s : S, u (x, s) = 1}

@[grind =]
theorem mem_symmKernelSimplex_iff [Fintype S] {u : X × S → ℝ} :
    u ∈ symmKernelSimplex X S ↔ (∀ x s, 0 ≤ u (x, s)) ∧ ∀ x, ∑ s : S, u (x, s) = 1 := by
  exact Iff.rfl

private def kernelToVec (U : X → PMF S) : X × S → ℝ := fun z ↦ (U z.1 z.2).toReal

private lemma kernelToVec_mem [Fintype S] (U : X → PMF S) :
    kernelToVec U ∈ symmKernelSimplex X S :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun x ↦ (U x).sum_toReal_eq_one⟩

private def vecToKernel [Fintype S] {u : X × S → ℝ} (hu : u ∈ symmKernelSimplex X S) :
    X → PMF S := fun x ↦ vecToPMF ⟨hu.1 x, hu.2 x⟩

private lemma vecToKernel_apply_toReal [Fintype S] {u : X × S → ℝ}
    (hu : u ∈ symmKernelSimplex X S) (x : X) (s : S) :
    (vecToKernel hu x s).toReal = u (x, s) := vecToPMF_apply_toReal ⟨hu.1 x, hu.2 x⟩ s

private lemma isCompact_symmKernelSimplex [Fintype S] : IsCompact (symmKernelSimplex X S) := by
  have h : symmKernelSimplex X S = (⋂ p : X × S, {u : X × S → ℝ | 0 ≤ u p}) ∩
      (⋂ x : X, {u : X × S → ℝ | ∑ s : S, u (x, s) = 1}) := by
    ext u; simp [symmKernelSimplex, Prod.forall]
  exact (isCompact_Icc (a := (0 : X × S → ℝ)) (b := 1)).of_isClosed_subset
    (h ▸ (isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const))
    fun u ⟨h0, h1⟩ ↦ ⟨fun ⟨x, s⟩ ↦ h0 x s, fun ⟨x, s⟩ ↦
      (Finset.single_le_sum (fun s' _ ↦ h0 x s') (Finset.mem_univ s)).trans_eq (h1 x)⟩

/-- The stochastic kernel simplex `symmKernelSimplex X S` is semialgebraic. -/
theorem isSemialgebraic_symmKernelSimplex [Finite X] [Fintype S] :
    TauCeti.IsSemialgebraic (symmKernelSimplex X S) := by
  have h : symmKernelSimplex X S =
      (⋂ p : X × S, {u : X × S → ℝ | 0 ≤ MvPolynomial.eval u (MvPolynomial.X p)}) ∩
        (⋂ x : X, {u : X × S → ℝ |
          MvPolynomial.eval u ((∑ s : S, MvPolynomial.X (x, s)) - 1) = 0}) := by
    ext u; simp [symmKernelSimplex, sub_eq_zero, Prod.forall]
  exact h ▸ (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _).inter
    (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _)

private lemma isSemialgebraic_probSimplex (α : Type*) [Fintype α] :
    TauCeti.IsSemialgebraic (probSimplex α) := by
  have h : probSimplex α = (fun p : α → ℝ ↦ p ∘ (Prod.snd : Unit × α → α)) ⁻¹'
      symmKernelSimplex Unit α := by ext p; simp [probSimplex, symmKernelSimplex]
  exact h ▸ isSemialgebraic_symmKernelSimplex.preimage_comp Prod.snd

/-- Product of probability simplices $\Delta(Y)^{X \times S} \subseteq \mathbb{R}^{X \times S
\times Y}$ parametrizing all finite-output AVCs `W : AVC X Y S`. -/
def avcSimplex (X Y S : Type*) [Fintype Y] : Set (X × S × Y → ℝ) :=
  {t | (∀ x s y, 0 ≤ t (x, s, y)) ∧ ∀ x s, ∑ y : Y, t (x, s, y) = 1}

@[grind =]
theorem mem_avcSimplex_iff [Fintype Y] {t : X × S × Y → ℝ} :
    t ∈ avcSimplex X Y S ↔
      (∀ x s y, 0 ≤ t (x, s, y)) ∧ ∀ x s, ∑ y : Y, t (x, s, y) = 1 := by
  exact Iff.rfl

/-- Construct an AVC `W : AVC X Y S` from a coordinate vector in `avcSimplex X Y S`. -/
def vecToAVC [Fintype Y] {t : X × S × Y → ℝ} (ht : t ∈ avcSimplex X Y S) : AVC X Y S :=
  fun x s ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (t (x, s, y))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ ht.1 x s y), ht.2 x s, ENNReal.ofReal_one])

private lemma vecToAVC_apply_toReal [Fintype Y] {t : X × S × Y → ℝ}
    (ht : t ∈ avcSimplex X Y S) (x : X) (s : S) (y : Y) :
    (vecToAVC ht x s y).toReal = t (x, s, y) := by
  simp [vecToAVC, ENNReal.toReal_ofReal (ht.1 x s y)]

/-- Every AVC coordinate vector `avcToVec W` lies in `avcSimplex X Y S`. -/
theorem avcToVec_mem_avcSimplex [Fintype Y] (W : AVC X Y S) :
    avcToVec W ∈ avcSimplex X Y S :=
  ⟨fun _ _ _ ↦ ENNReal.toReal_nonneg, fun x s ↦ (W x s).sum_toReal_eq_one⟩

@[simp, grind =]
theorem avcToVec_vecToAVC [Fintype Y] {t : X × S × Y → ℝ} (ht : t ∈ avcSimplex X Y S) :
    avcToVec (vecToAVC ht) = t := funext fun ⟨x, s, y⟩ ↦ vecToAVC_apply_toReal ht x s y

@[simp, grind =]
theorem vecToAVC_avcToVec [Fintype Y] (W : AVC X Y S) :
    vecToAVC (avcToVec_mem_avcSimplex W) = W :=
  avcToVec_injective (avcToVec_vecToAVC (avcToVec_mem_avcSimplex W))

/-- The image of `avcToVec : AVC X Y S → (X × S × Y → ℝ)` is `avcSimplex X Y S`. -/
theorem range_avcToVec [Fintype Y] :
    Set.range (avcToVec : AVC X Y S → X × S × Y → ℝ) = avcSimplex X Y S := by
  ext t
  exact ⟨fun ⟨W, hW⟩ ↦ hW ▸ avcToVec_mem_avcSimplex W,
    fun ht ↦ ⟨vecToAVC ht, avcToVec_vecToAVC ht⟩⟩

/-- Equivalence between `AVC X Y S` and the channel simplex `avcSimplex X Y S`. -/
def avcSimplexEquiv [Fintype Y] : AVC X Y S ≃ avcSimplex X Y S where
  toFun W := ⟨avcToVec W, avcToVec_mem_avcSimplex W⟩
  invFun t := vecToAVC t.2
  left_inv := vecToAVC_avcToVec
  right_inv t := Subtype.ext (avcToVec_vecToAVC t.2)

@[simp, grind =]
theorem avcSimplexEquiv_apply [Fintype Y] (W : AVC X Y S) :
    (avcSimplexEquiv W : X × S × Y → ℝ) = avcToVec W := by rfl

@[simp, grind =]
theorem avcSimplexEquiv_symm_apply [Fintype Y] (t : avcSimplex X Y S) :
    avcSimplexEquiv.symm t = vecToAVC t.2 := by rfl

private lemma avcToVec_image_compl_eq_sdiff [Fintype Y] (P : AVC X Y S → Prop) :
    avcToVec '' {W : AVC X Y S | ¬ P W} =
      avcSimplex X Y S \ (avcToVec '' {W : AVC X Y S | P W}) := by
  ext t
  simp only [mem_image, mem_ofPred_eq, mem_sdiff]
  exact ⟨fun ⟨W, hP, h⟩ ↦ h ▸ ⟨avcToVec_mem_avcSimplex W, fun ⟨_, h', e⟩ ↦
      hP (avcToVec_injective e ▸ h')⟩,
    fun ⟨ht, hn⟩ ↦ ⟨vecToAVC ht, fun hP ↦ hn ⟨vecToAVC ht, hP, avcToVec_vecToAVC ht⟩,
      avcToVec_vecToAVC ht⟩⟩

/-- The channel simplex `avcSimplex X Y S` is semialgebraic. -/
theorem isSemialgebraic_avcSimplex [Finite X] [Fintype Y] [Finite S] :
    TauCeti.IsSemialgebraic (avcSimplex X Y S) := by
  have h : avcSimplex X Y S =
      (fun t : X × S × Y → ℝ ↦ t ∘ fun z : (X × S) × Y ↦ (z.1.1, z.1.2, z.2)) ⁻¹'
        symmKernelSimplex (X × S) Y := by ext t; simp [avcSimplex, symmKernelSimplex]
  exact h ▸ isSemialgebraic_symmKernelSimplex.preimage_comp _

private lemma isSemialgebraic_avcToVec_image_not [Finite X] [Finite Y] [Finite S]
    {P : AVC X Y S → Prop} (hP : TauCeti.IsSemialgebraic (avcToVec '' {W | P W})) :
    TauCeti.IsSemialgebraic (avcToVec '' {W | ¬ P W}) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [avcToVec_image_compl_eq_sdiff]
  exact isSemialgebraic_avcSimplex.sdiff hP

/-- Sum-of-squares polynomial on `(X × S × Y) ⊕ (X × S)` whose zero locus encodes the
symmetrizability equations
$\sum_{s \in S} W(y \mid x_1, s)\, U(s \mid x_2) =
\sum_{s \in S} W(y \mid x_2, s)\, U(s \mid x_1)$. -/
def symmPoly (X Y S : Type*) [Fintype X] [Fintype Y] [Fintype S] :
    MvPolynomial ((X × S × Y) ⊕ (X × S)) ℝ :=
  ∑ x₁ : X, ∑ x₂ : X, ∑ y : Y,
    ((∑ s : S, MvPolynomial.X (.inl (x₁, s, y)) * MvPolynomial.X (.inr (x₂, s))) -
      ∑ s : S, MvPolynomial.X (.inl (x₂, s, y)) * MvPolynomial.X (.inr (x₁, s))) ^ 2

private lemma eval_symmPoly_eq_zero_iff_vec [Fintype X] [Fintype Y] [Fintype S]
    (t : X × S × Y → ℝ) (u : X × S → ℝ) :
    MvPolynomial.eval (Sum.elim t u) (symmPoly X Y S) = 0 ↔
      ∀ x₁ x₂ : X, ∀ y : Y,
        (∑ s : S, t (x₁, s, y) * u (x₂, s)) = ∑ s : S, t (x₂, s, y) * u (x₁, s) := by
  simp only [symmPoly, map_sum, map_pow, map_sub, map_mul, MvPolynomial.eval_X,
    Sum.elim_inl, Sum.elim_inr]
  exact sum3_sq_sub_eq_zero_iff _ _

/-- `symmPoly X Y S` vanishes at `(avcToVec W, U)` if and only if `U ∈ symmetrizerSet W`. -/
theorem eval_symmPoly_eq_zero_iff [Fintype X] [Fintype Y] [Fintype S]
    (W : AVC X Y S) (U : X → PMF S) :
    MvPolynomial.eval (Sum.elim (avcToVec W) (fun z : X × S ↦ (U z.1 z.2).toReal))
      (symmPoly X Y S) = 0 ↔ U ∈ symmetrizerSet W := by
  rw [mem_symmetrizerSet_iff]
  exact eval_symmPoly_eq_zero_iff_vec (avcToVec W) (kernelToVec U)

end ChannelAndStrategySimplices

/-! ### Unconstrained partial-knowledge Denial-of-Service sets -/

section UnconstrainedPartialDoS

variable {X Y S : Type*}

/-- Coordinate vector set of symmetrizable AVCs (susceptible to partial-knowledge DoS). -/
def avcPartialDoSVecSet (X Y S : Type*) [Fintype S] : Set (X × S × Y → ℝ) :=
  avcToVec '' {W : AVC X Y S | IsSymmetrizable W}

/-- Coordinate vector set of non-symmetrizable AVCs (immune to partial-knowledge DoS). -/
def avcNoPartialDoSVecSet (X Y S : Type*) [Fintype S] : Set (X × S × Y → ℝ) :=
  avcToVec '' {W : AVC X Y S | ¬ IsSymmetrizable W}

/-- Existential polynomial characterization of `avcPartialDoSVecSet X Y S`. -/
theorem avcPartialDoSVecSet_eq_exists [Fintype X] [Fintype Y] [Fintype S] :
    avcPartialDoSVecSet X Y S = {t : X × S × Y → ℝ | ∃ u : X × S → ℝ,
      Sum.elim t u ∈ {z : (X × S × Y) ⊕ (X × S) → ℝ |
        z ∘ Sum.inl ∈ avcSimplex X Y S ∧ z ∘ Sum.inr ∈ symmKernelSimplex X S ∧
        MvPolynomial.eval z (symmPoly X Y S) = 0}} := by
  ext t
  simp only [avcPartialDoSVecSet, mem_image, mem_ofPred_eq, isSymmetrizable_iff, Set.Nonempty,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun ⟨W, ⟨U, hU⟩, h⟩ ↦ h ▸ ⟨kernelToVec U, avcToVec_mem_avcSimplex W, kernelToVec_mem U,
      (eval_symmPoly_eq_zero_iff W U).mpr hU⟩,
    fun ⟨u, ht, hu, hpoly⟩ ↦ ⟨vecToAVC ht, ⟨vecToKernel hu,
      mem_symmetrizerSet_iff.mpr fun x₁ x₂ y ↦ by
        simpa [vecToAVC_apply_toReal ht, vecToKernel_apply_toReal hu] using
          (eval_symmPoly_eq_zero_iff_vec t u).mp hpoly x₁ x₂ y⟩, avcToVec_vecToAVC ht⟩⟩

/-- `avcNoPartialDoSVecSet X Y S` is the relative complement of `avcPartialDoSVecSet X Y S` inside
`avcSimplex X Y S`. -/
theorem avcNoPartialDoSVecSet_eq_sdiff [Fintype Y] [Fintype S] :
    avcNoPartialDoSVecSet X Y S = avcSimplex X Y S \ avcPartialDoSVecSet X Y S :=
  avcToVec_image_compl_eq_sdiff IsSymmetrizable

/-- The partial-knowledge DoS channel set `avcPartialDoSVecSet X Y S` is semialgebraic. -/
theorem isSemialgebraic_avcPartialDoSVecSet [Finite X] [Finite Y] [Fintype S] :
    TauCeti.IsSemialgebraic (avcPartialDoSVecSet X Y S) := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  rw [avcPartialDoSVecSet_eq_exists]
  exact ((isSemialgebraic_avcSimplex.preimage_comp Sum.inl).inter
    ((isSemialgebraic_symmKernelSimplex.preimage_comp Sum.inr).inter
      (TauCeti.isSemialgebraic_eval_eq_zero (symmPoly X Y S)))).setOf_exists_sumElim

/-- The non-symmetrizable channel set `avcNoPartialDoSVecSet X Y S` is semialgebraic. -/
theorem isSemialgebraic_avcNoPartialDoSVecSet [Finite X] [Finite Y] [Fintype S] :
    TauCeti.IsSemialgebraic (avcNoPartialDoSVecSet X Y S) :=
  isSemialgebraic_avcToVec_image_not isSemialgebraic_avcPartialDoSVecSet

/-- The ambient complement `(avcPartialDoSVecSet X Y S)ᶜ` is semialgebraic. -/
theorem isSemialgebraic_compl_avcPartialDoSVecSet [Finite X] [Finite Y] [Fintype S] :
    TauCeti.IsSemialgebraic (avcPartialDoSVecSet X Y S)ᶜ :=
  isSemialgebraic_avcPartialDoSVecSet.compl

end UnconstrainedPartialDoS

/-! ### Unconstrained full-knowledge Denial-of-Service sets -/

section UnconstrainedFullDoS

variable {X Y S : Type*}

/-- Coordinate vector set of AVCs with pairwise-intersecting output convex hulls (susceptible to
full-knowledge DoS). -/
def avcFullDoSVecSet (X Y S : Type*) : Set (X × S × Y → ℝ) :=
  avcToVec '' {W : AVC X Y S |
    ∀ x₁ x₂ : X, ¬ Disjoint (outputConvexHull W x₁) (outputConvexHull W x₂)}

/-- Coordinate vector set of AVCs with at least one pair of disjoint output convex hulls (immune to
full-knowledge DoS). -/
def avcNoFullDoSVecSet (X Y S : Type*) : Set (X × S × Y → ℝ) :=
  avcToVec '' {W : AVC X Y S |
    ∃ x₁ x₂ : X, Disjoint (outputConvexHull W x₁) (outputConvexHull W x₂)}

/-- When `X` is finite and `S` is nonempty, `avcFullDoSVecSet X Y S` coincides with the coordinate
image of AVCs having zero deterministic maximum-error capacity. -/
theorem avcFullDoSVecSet_eq_maxCapacity_zero [Finite X] [Fintype Y] [Finite S] [Nonempty S] :
    avcFullDoSVecSet X Y S = avcToVec '' {W : AVC X Y S | avcMaxCapacity W = 0} := by
  simp only [avcFullDoSVecSet, avcMaxCapacity_eq_zero_iff]

/-- When `X` is finite and `S` is nonempty, `avcNoFullDoSVecSet X Y S` coincides with the coordinate
image of AVCs having strictly positive deterministic maximum-error capacity. -/
theorem avcNoFullDoSVecSet_eq_maxCapacity_pos [Finite X] [Fintype Y] [Finite S] [Nonempty S] :
    avcNoFullDoSVecSet X Y S = avcToVec '' {W : AVC X Y S | 0 < avcMaxCapacity W} := by
  simp only [avcNoFullDoSVecSet, avcMaxCapacity_pos_iff]

/-- Set of pairs of state-distribution families `(U₁, U₂) : (X × X → PMF S) × (X × X → PMF S)`
equalizing `avgChannel W (U₁ (x₁, x₂)) x₁` and `avgChannel W (U₂ (x₁, x₂)) x₂` for all inputs
`(x₁, x₂)`. -/
def fullSymmPairSet (W : AVC X Y S) : Set ((X × X → PMF S) × (X × X → PMF S)) :=
  {U | ∀ x₁ x₂ : X, avgChannel W (U.1 (x₁, x₂)) x₁ = avgChannel W (U.2 (x₁, x₂)) x₂}

@[grind =]
theorem mem_fullSymmPairSet_iff {W : AVC X Y S}
    {U : (X × X → PMF S) × (X × X → PMF S)} :
    U ∈ fullSymmPairSet W ↔
      ∀ x₁ x₂ : X, avgChannel W (U.1 (x₁, x₂)) x₁ = avgChannel W (U.2 (x₁, x₂)) x₂ := by
  exact Iff.rfl

private lemma fullSymmPairSet_nonempty_iff (W : AVC X Y S) :
    (fullSymmPairSet W).Nonempty ↔
      ∀ x₁ x₂ : X, ¬ Disjoint (outputConvexHull W x₁) (outputConvexHull W x₂) := by
  refine ⟨fun ⟨⟨U₁, U₂⟩, hU⟩ x₁ x₂ ↦ Set.not_disjoint_iff.mpr ⟨avgChannel W (U₁ (x₁, x₂)) x₁,
      avgChannel_mem_outputConvexHull W (U₁ (x₁, x₂)) x₁,
      hU x₁ x₂ ▸ avgChannel_mem_outputConvexHull W (U₂ (x₁, x₂)) x₂⟩, fun h ↦ ?_⟩
  have hex : ∀ z : X × X, ∃ q₁ q₂ : PMF S, avgChannel W q₁ z.1 = avgChannel W q₂ z.2 := fun z ↦ by
    obtain ⟨_, hp₁, hp₂⟩ := Set.not_disjoint_iff.mp (h z.1 z.2)
    obtain ⟨q₁, rfl⟩ := mem_outputConvexHull_iff.mp hp₁
    obtain ⟨q₂, hq₂⟩ := mem_outputConvexHull_iff.mp hp₂
    exact ⟨q₁, q₂, by rw [avgChannel_apply, avgChannel_apply]; exact hq₂.symm⟩
  choose U₁ U₂ hU using hex
  exact ⟨(U₁, U₂), fun x₁ x₂ ↦ hU (x₁, x₂)⟩

private lemma mem_fullSymmPairSet_iff_sum [Fintype S] {W : AVC X Y S}
    {U : (X × X → PMF S) × (X × X → PMF S)} :
    U ∈ fullSymmPairSet W ↔ ∀ x₁ x₂ : X, ∀ y : Y,
      (∑ s : S, (W x₁ s y).toReal * (U.1 (x₁, x₂) s).toReal) =
        ∑ s : S, (W x₂ s y).toReal * (U.2 (x₁, x₂) s).toReal := by
  simp only [mem_fullSymmPairSet_iff, PMF.ext_iff]
  refine forall₃_congr fun x₁ x₂ y ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' ((avgChannel W (U.1 (x₁, x₂)) x₁).apply_ne_top y)
    ((avgChannel W (U.2 (x₁, x₂)) x₂).apply_ne_top y),
    toReal_avgChannel_apply, toReal_avgChannel_apply]
  simp only [mul_comm]

/-- Sum-of-squares polynomial on `(X × S × Y) ⊕ (((X × X) × S) ⊕ ((X × X) × S))` encoding
pairwise-intersecting output convex hulls via two independent state-distribution families
`u₁, u₂ : (X × X) × S → ℝ`. -/
def fullSymmPoly (X Y S : Type*) [Fintype X] [Fintype Y] [Fintype S] :
    MvPolynomial ((X × S × Y) ⊕ (((X × X) × S) ⊕ ((X × X) × S))) ℝ :=
  ∑ x₁ : X, ∑ x₂ : X, ∑ y : Y,
    ((∑ s : S, MvPolynomial.X (.inl (x₁, s, y)) * MvPolynomial.X (.inr (.inl ((x₁, x₂), s)))) -
      ∑ s : S, MvPolynomial.X (.inl (x₂, s, y)) * MvPolynomial.X (.inr (.inr ((x₁, x₂), s)))) ^ 2

private lemma eval_fullSymmPoly_eq_zero_iff_vec [Fintype X] [Fintype Y] [Fintype S]
    (t : X × S × Y → ℝ) (u : ((X × X) × S) ⊕ ((X × X) × S) → ℝ) :
    MvPolynomial.eval (Sum.elim t u) (fullSymmPoly X Y S) = 0 ↔
      ∀ x₁ x₂ : X, ∀ y : Y,
        (∑ s : S, t (x₁, s, y) * u (.inl ((x₁, x₂), s))) =
          ∑ s : S, t (x₂, s, y) * u (.inr ((x₁, x₂), s)) := by
  simp only [fullSymmPoly, map_sum, map_pow, map_sub, map_mul, MvPolynomial.eval_X,
    Sum.elim_inl, Sum.elim_inr]
  exact sum3_sq_sub_eq_zero_iff _ _

/-- `avcNoFullDoSVecSet X Y S` is the relative complement of `avcFullDoSVecSet X Y S` inside
`avcSimplex X Y S`. -/
theorem avcNoFullDoSVecSet_eq_sdiff [Fintype Y] :
    avcNoFullDoSVecSet X Y S = avcSimplex X Y S \ avcFullDoSVecSet X Y S :=
  (show avcNoFullDoSVecSet X Y S = avcToVec '' {W : AVC X Y S |
      ¬ ∀ x₁ x₂ : X, ¬ Disjoint (outputConvexHull W x₁) (outputConvexHull W x₂)} by
    simp only [avcNoFullDoSVecSet, not_forall, not_not]) ▸ avcToVec_image_compl_eq_sdiff _

/-- The full-knowledge DoS channel set `avcFullDoSVecSet X Y S` is semialgebraic. -/
theorem isSemialgebraic_avcFullDoSVecSet [Finite X] [Finite Y] [Finite S] :
    TauCeti.IsSemialgebraic (avcFullDoSVecSet X Y S) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype S := Fintype.ofFinite S
  have h_eq : avcFullDoSVecSet X Y S =
      {t : X × S × Y → ℝ | ∃ u : ((X × X) × S) ⊕ ((X × X) × S) → ℝ,
        Sum.elim t u ∈ {z : (X × S × Y) ⊕ (((X × X) × S) ⊕ ((X × X) × S)) → ℝ |
          z ∘ Sum.inl ∈ avcSimplex X Y S ∧
          z ∘ (Sum.inr ∘ Sum.inl) ∈ symmKernelSimplex (X × X) S ∧
          z ∘ (Sum.inr ∘ Sum.inr) ∈ symmKernelSimplex (X × X) S ∧
          MvPolynomial.eval z (fullSymmPoly X Y S) = 0}} := by
    ext t
    simp only [avcFullDoSVecSet, mem_image, mem_ofPred_eq, ← fullSymmPairSet_nonempty_iff,
      Set.Nonempty, Sum.elim_comp_inl]
    constructor
    · rintro ⟨W, ⟨⟨U₁, U₂⟩, hU⟩, rfl⟩
      exact ⟨Sum.elim (kernelToVec U₁) (kernelToVec U₂), avcToVec_mem_avcSimplex W,
        kernelToVec_mem U₁, kernelToVec_mem U₂,
        (eval_fullSymmPoly_eq_zero_iff_vec _ _).mpr (mem_fullSymmPairSet_iff_sum.mp hU)⟩
    · rintro ⟨u, ht, hu₁, hu₂, hpoly⟩
      refine ⟨vecToAVC ht, ⟨(vecToKernel hu₁, vecToKernel hu₂),
        mem_fullSymmPairSet_iff_sum.mpr fun x₁ x₂ y ↦ ?_⟩, avcToVec_vecToAVC ht⟩
      simpa [vecToAVC_apply_toReal ht, vecToKernel_apply_toReal hu₁,
        vecToKernel_apply_toReal hu₂] using
        (eval_fullSymmPoly_eq_zero_iff_vec t u).mp hpoly x₁ x₂ y
  exact h_eq ▸ ((isSemialgebraic_avcSimplex.preimage_comp Sum.inl).inter
    ((isSemialgebraic_symmKernelSimplex.preimage_comp (Sum.inr ∘ Sum.inl)).inter
      ((isSemialgebraic_symmKernelSimplex.preimage_comp (Sum.inr ∘ Sum.inr)).inter
        (TauCeti.isSemialgebraic_eval_eq_zero (fullSymmPoly X Y S))))).setOf_exists_sumElim

/-- The complement `avcNoFullDoSVecSet X Y S` inside the channel simplex is semialgebraic. -/
theorem isSemialgebraic_avcNoFullDoSVecSet [Finite X] [Finite Y] [Finite S] :
    TauCeti.IsSemialgebraic (avcNoFullDoSVecSet X Y S) :=
  (show avcNoFullDoSVecSet X Y S = avcToVec '' {W : AVC X Y S |
      ¬ ∀ x₁ x₂ : X, ¬ Disjoint (outputConvexHull W x₁) (outputConvexHull W x₂)} by
    simp only [avcNoFullDoSVecSet, not_forall, not_not]) ▸
    isSemialgebraic_avcToVec_image_not isSemialgebraic_avcFullDoSVecSet

/-- The ambient complement `(avcFullDoSVecSet X Y S)ᶜ` is semialgebraic. -/
theorem isSemialgebraic_compl_avcFullDoSVecSet [Finite X] [Finite Y] [Finite S] :
    TauCeti.IsSemialgebraic (avcFullDoSVecSet X Y S)ᶜ :=
  isSemialgebraic_avcFullDoSVecSet.compl

end UnconstrainedFullDoS

/-! ### State-constrained symmetrizability thresholds and sets -/

section StateConstrainedSymmetrizability

variable {X Y S : Type*}

/-- Expected state cost $\sum_{x \in X} \sum_{s \in S} P(x)\, U(s \mid x)\, l(s)$ of a stochastic
kernel `U : X → PMF S` under input law `P : PMF X` and state cost `l : S → ℝ`. -/
def symmStateCost [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (U : X → PMF S) : ℝ :=
  ∑ x : X, ∑ s : S, (P x).toReal * (U x s).toReal * l s

/-- State-constrained symmetrizability threshold
$\Lambda_0(P, W) = \inf_{U \in \mathcal{U}(W)} \sum_{x, s} P(x)\, U(s \mid x)\, l(s)$ in `EReal`,
equal to `⊤` whenever `W` is not symmetrizable. -/
def symmThreshold [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (W : AVC X Y S) : EReal :=
  ⨅ U ∈ symmetrizerSet W, (symmStateCost l P U : EReal)

/-- For a non-symmetrizable AVC, `symmThreshold l P W = ⊤`. -/
theorem symmThreshold_of_not_isSymmetrizable [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X)
    {W : AVC X Y S} (hW : ¬ IsSymmetrizable W) : symmThreshold l P W = ⊤ := by
  rw [isSymmetrizable_iff] at hW
  simp [symmThreshold, Set.not_nonempty_iff_eq_empty.mp hW]

private def symmKernelVecSet [Fintype S] (W : AVC X Y S) : Set (X × S → ℝ) :=
  {u ∈ symmKernelSimplex X S | ∀ x₁ x₂ : X, ∀ y : Y,
    (∑ s : S, (W x₁ s y).toReal * u (x₂, s)) = ∑ s : S, (W x₂ s y).toReal * u (x₁, s)}

private lemma isCompact_symmKernelVecSet [Fintype S] (W : AVC X Y S) :
    IsCompact (symmKernelVecSet W) := by
  have h : symmKernelVecSet W = symmKernelSimplex X S ∩ ⋂ x₁ : X, ⋂ x₂ : X, ⋂ y : Y,
      {u : X × S → ℝ |
        (∑ s : S, (W x₁ s y).toReal * u (x₂, s)) = ∑ s : S, (W x₂ s y).toReal * u (x₁, s)} := by
    ext u; simp [symmKernelVecSet]
  exact isCompact_symmKernelSimplex.of_isClosed_subset
    (h ▸ isCompact_symmKernelSimplex.isClosed.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)))
    fun _ hu ↦ hu.1

/-- Compactness attainment: whenever `W` is symmetrizable, `symmStateCost l P` attains its minimum
on `symmetrizerSet W`. -/
theorem exists_isLeast_symmStateCost_of_isSymmetrizable [Fintype X] [Fintype S]
    (l : S → ℝ) (P : PMF X) {W : AVC X Y S} (hW : IsSymmetrizable W) :
    ∃ U ∈ symmetrizerSet W, ∀ U' ∈ symmetrizerSet W,
      symmStateCost l P U ≤ symmStateCost l P U' := by
  obtain ⟨U₀, hU₀⟩ := isSymmetrizable_iff.mp hW
  let cost : (X × S → ℝ) → ℝ := fun u ↦ ∑ x : X, ∑ s : S, (P x).toReal * u (x, s) * l s
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_symmKernelVecSet W).exists_isMinOn
    ⟨kernelToVec U₀, kernelToVec_mem U₀, mem_symmetrizerSet_iff.mp hU₀⟩
    (show Continuous cost by fun_prop).continuousOn
  exact ⟨vecToKernel hu₀.1,
    mem_symmetrizerSet_iff.mpr fun x₁ x₂ y ↦ by
      simpa [vecToKernel_apply_toReal hu₀.1] using hu₀.2 x₁ x₂ y,
    fun U' hU' ↦ by
      simpa [symmStateCost, cost, kernelToVec, vecToKernel_apply_toReal hu₀.1] using
        hmin ⟨kernelToVec_mem U', mem_symmetrizerSet_iff.mp hU'⟩⟩

/-- Strict upper-bound characterization of `symmThreshold l P W`. -/
theorem symmThreshold_lt_iff [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (W : AVC X Y S)
    (Λ : ℝ) :
    symmThreshold l P W < (Λ : EReal) ↔ ∃ U ∈ symmetrizerSet W, symmStateCost l P U < Λ := by
  simp only [symmThreshold, iInf_lt_iff, EReal.coe_lt_coe_iff, exists_prop]

/-- Weak upper-bound characterization of `symmThreshold l P W`. -/
theorem symmThreshold_le_iff [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (W : AVC X Y S)
    (Λ : ℝ) :
    symmThreshold l P W ≤ (Λ : EReal) ↔ ∃ U ∈ symmetrizerSet W, symmStateCost l P U ≤ Λ := by
  by_cases hW : IsSymmetrizable W
  · obtain ⟨U₀, hU₀, hmin⟩ := exists_isLeast_symmStateCost_of_isSymmetrizable l P hW
    have heq : symmThreshold l P W = (symmStateCost l P U₀ : EReal) :=
      le_antisymm (biInf_le (fun U' ↦ (symmStateCost l P U' : EReal)) hU₀)
        (le_iInf₂ fun U' hU' ↦ EReal.coe_le_coe_iff.mpr (hmin U' hU'))
    rw [heq, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ ⟨U₀, hU₀, h⟩, fun ⟨U, hU, hle⟩ ↦ (hmin U hU).trans hle⟩
  · rw [symmThreshold_of_not_isSymmetrizable l P hW]
    rw [isSymmetrizable_iff] at hW
    simp [Set.not_nonempty_iff_eq_empty.mp hW]

/-- Weak lower-bound characterization of `symmThreshold l P W`. -/
theorem le_symmThreshold_iff [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (W : AVC X Y S)
    (Λ : ℝ) :
    (Λ : EReal) ≤ symmThreshold l P W ↔ ∀ U ∈ symmetrizerSet W, Λ ≤ symmStateCost l P U := by
  rw [← not_lt, symmThreshold_lt_iff]; push Not; rfl

/-- Strict lower-bound characterization of `symmThreshold l P W`. -/
theorem lt_symmThreshold_iff [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (W : AVC X Y S)
    (Λ : ℝ) :
    (Λ : EReal) < symmThreshold l P W ↔ ∀ U ∈ symmetrizerSet W, Λ < symmStateCost l P U := by
  rw [← not_le, symmThreshold_le_iff]; push Not; rfl

/-- Coordinate set of AVCs satisfying `symmThreshold l P W < Λ`. -/
def avcStateSymmLtVecSet [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    Set (X × S × Y → ℝ) := avcToVec '' {W : AVC X Y S | symmThreshold l P W < (Λ : EReal)}

/-- Coordinate set of AVCs satisfying `symmThreshold l P W ≤ Λ`. -/
def avcStateSymmLeVecSet [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    Set (X × S × Y → ℝ) := avcToVec '' {W : AVC X Y S | symmThreshold l P W ≤ (Λ : EReal)}

/-- Coordinate set of AVCs satisfying `Λ ≤ symmThreshold l P W`. -/
def avcStateSymmGeVecSet [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    Set (X × S × Y → ℝ) := avcToVec '' {W : AVC X Y S | (Λ : EReal) ≤ symmThreshold l P W}

/-- Coordinate set of AVCs satisfying `Λ < symmThreshold l P W`. -/
def avcStateSymmGtVecSet [Fintype X] [Fintype S] (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    Set (X × S × Y → ℝ) := avcToVec '' {W : AVC X Y S | (Λ : EReal) < symmThreshold l P W}

private lemma isSemialgebraic_avcStateSymm_rel [Fintype X] [Finite Y] [Fintype S]
    (l : S → ℝ) (P : PMF X) (Λ : ℝ) (r : ℝ → ℝ → Prop)
    (hr : ∀ (p q : MvPolynomial ((X × S × Y) ⊕ (X × S)) ℝ),
      TauCeti.IsSemialgebraic {z | r (MvPolynomial.eval z p) (MvPolynomial.eval z q)}) :
    TauCeti.IsSemialgebraic (avcToVec (Y := Y) ''
      {W : AVC X Y S | ∃ U ∈ symmetrizerSet W, r (symmStateCost l P U) Λ}) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  let cPoly : MvPolynomial ((X × S × Y) ⊕ (X × S)) ℝ :=
    ∑ x : X, ∑ s : S, MvPolynomial.C ((P x).toReal * l s) * MvPolynomial.X (.inr (x, s))
  have hc : ∀ (t : X × S × Y → ℝ) (u : X × S → ℝ), MvPolynomial.eval (Sum.elim t u) cPoly =
      ∑ x : X, ∑ s : S, (P x).toReal * u (x, s) * l s := fun t u ↦ by
    simp only [cPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h_eq : avcToVec (Y := Y) ''
      {W : AVC X Y S | ∃ U ∈ symmetrizerSet W, r (symmStateCost l P U) Λ} =
      {t : X × S × Y → ℝ | ∃ u : X × S → ℝ,
        Sum.elim t u ∈ {z : (X × S × Y) ⊕ (X × S) → ℝ |
          z ∘ Sum.inl ∈ avcSimplex X Y S ∧ z ∘ Sum.inr ∈ symmKernelSimplex X S ∧
          MvPolynomial.eval z (symmPoly X Y S) = 0 ∧
          r (MvPolynomial.eval z cPoly) (MvPolynomial.eval z (MvPolynomial.C Λ))}} := by
    ext t
    simp only [mem_image, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, hc,
      MvPolynomial.eval_C]
    constructor
    · rintro ⟨W, ⟨U, hU, hrU⟩, rfl⟩
      exact ⟨kernelToVec U, avcToVec_mem_avcSimplex W, kernelToVec_mem U,
        (eval_symmPoly_eq_zero_iff W U).mpr hU, hrU⟩
    · rintro ⟨u, ht, hu, hpoly, hru⟩
      refine ⟨vecToAVC ht, ⟨vecToKernel hu, mem_symmetrizerSet_iff.mpr fun x₁ x₂ y ↦ ?_,
        by simpa [symmStateCost, vecToKernel_apply_toReal hu] using hru⟩, avcToVec_vecToAVC ht⟩
      simpa [vecToAVC_apply_toReal ht, vecToKernel_apply_toReal hu] using
        (eval_symmPoly_eq_zero_iff_vec t u).mp hpoly x₁ x₂ y
  exact h_eq ▸ ((isSemialgebraic_avcSimplex.preimage_comp Sum.inl).inter
    ((isSemialgebraic_symmKernelSimplex.preimage_comp Sum.inr).inter
      ((TauCeti.isSemialgebraic_eval_eq_zero (symmPoly X Y S)).inter
        (hr _ _)))).setOf_exists_sumElim

/-- The state-constrained channel set `{W | symmThreshold l P W < Λ}` is semialgebraic. -/
theorem isSemialgebraic_avcStateSymmLtVecSet [Fintype X] [Finite Y] [Fintype S]
    (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    TauCeti.IsSemialgebraic (avcStateSymmLtVecSet (Y := Y) l P Λ) := by
  simp only [avcStateSymmLtVecSet, symmThreshold_lt_iff]
  exact isSemialgebraic_avcStateSymm_rel l P Λ (· < ·) TauCeti.isSemialgebraic_eval_lt

/-- The state-constrained channel set `{W | symmThreshold l P W ≤ Λ}` is semialgebraic. -/
theorem isSemialgebraic_avcStateSymmLeVecSet [Fintype X] [Finite Y] [Fintype S]
    (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    TauCeti.IsSemialgebraic (avcStateSymmLeVecSet (Y := Y) l P Λ) := by
  simp only [avcStateSymmLeVecSet, symmThreshold_le_iff]
  exact isSemialgebraic_avcStateSymm_rel l P Λ (· ≤ ·) TauCeti.isSemialgebraic_eval_le

/-- The state-constrained channel set `{W | Λ ≤ symmThreshold l P W}` is semialgebraic. -/
theorem isSemialgebraic_avcStateSymmGeVecSet [Fintype X] [Finite Y] [Fintype S]
    (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    TauCeti.IsSemialgebraic (avcStateSymmGeVecSet (Y := Y) l P Λ) :=
  (show avcStateSymmGeVecSet (Y := Y) l P Λ =
      avcToVec '' {W : AVC X Y S | ¬ symmThreshold l P W < (Λ : EReal)} by
    simp only [avcStateSymmGeVecSet, not_lt]) ▸
    isSemialgebraic_avcToVec_image_not (isSemialgebraic_avcStateSymmLtVecSet l P Λ)

/-- The state-constrained channel set `{W | Λ < symmThreshold l P W}` is semialgebraic. -/
theorem isSemialgebraic_avcStateSymmGtVecSet [Fintype X] [Finite Y] [Fintype S]
    (l : S → ℝ) (P : PMF X) (Λ : ℝ) :
    TauCeti.IsSemialgebraic (avcStateSymmGtVecSet (Y := Y) l P Λ) :=
  (show avcStateSymmGtVecSet (Y := Y) l P Λ =
      avcToVec '' {W : AVC X Y S | ¬ symmThreshold l P W ≤ (Λ : EReal)} by
    simp only [avcStateSymmGtVecSet, not_le]) ▸
    isSemialgebraic_avcToVec_image_not (isSemialgebraic_avcStateSymmLeVecSet l P Λ)

end StateConstrainedSymmetrizability

/-! ### Input- and state-constrained Denial-of-Service sets -/

section InputAndStateConstrainedDoS

variable {X Y S : Type*}

/-- Expected input cost $\sum_{x \in X} P(x)\, g(x)$ of an input distribution `P : PMF X` under
cost function `g : X → ℝ`. -/
def inputExpectedCost [Fintype X] (g : X → ℝ) (P : PMF X) : ℝ :=
  ∑ x : X, (P x).toReal * g x

/-- Set of AVCs subject to partial-knowledge DoS under input cost constraint `(g, Γ)` and state
cost constraint `(l, Λ)`. -/
def avcConstrainedPartialDoSSet [Fintype X] [Fintype S] (g : X → ℝ) (l : S → ℝ) (Γ Λ : ℝ) :
    Set (AVC X Y S) :=
  {W | ∀ P : PMF X, inputExpectedCost g P ≤ Γ → symmThreshold l P W < (Λ : EReal)}

@[grind =]
theorem mem_avcConstrainedPartialDoSSet_iff [Fintype X] [Fintype S] (g : X → ℝ) (l : S → ℝ)
    (Γ Λ : ℝ) {W : AVC X Y S} :
    W ∈ avcConstrainedPartialDoSSet g l Γ Λ ↔
      ∀ P : PMF X, inputExpectedCost g P ≤ Γ → symmThreshold l P W < (Λ : EReal) := by
  exact Iff.rfl

/-- Supremum characterization of `avcConstrainedPartialDoSSet`: pointwise strict threshold bounds
over admissible input distributions are equivalent to a strict bound on their supremum. -/
theorem mem_avcConstrainedPartialDoSSet_iff_sSup_lt [Fintype X] [Fintype S]
    (g : X → ℝ) (l : S → ℝ) (Γ Λ : ℝ) (W : AVC X Y S) :
    W ∈ avcConstrainedPartialDoSSet g l Γ Λ ↔
      (⨆ P ∈ {P : PMF X | inputExpectedCost g P ≤ Γ}, symmThreshold l P W) < (Λ : EReal) := by
  refine ⟨fun hW ↦ ?_, fun hlt P hP ↦ (le_biSup (fun P' ↦ symmThreshold l P' W) hP).trans_lt hlt⟩
  let D : Set (X → ℝ) := probSimplex X ∩ {p : X → ℝ | ∑ x : X, p x * g x ≤ Γ}
  have hD_comp : IsCompact D := (isCompact_probSimplex X).of_isClosed_subset
    ((isCompact_probSimplex X).isClosed.inter (isClosed_le (by fun_prop) continuous_const))
    Set.inter_subset_left
  have hex : ∀ p : D, ∃ U ∈ symmetrizerSet W,
      ∑ x : X, ∑ s : S, p.1 x * (U x s).toReal * l s < Λ := fun ⟨p, hp, hpg⟩ ↦ by
    obtain ⟨U, hU, hlt⟩ := (symmThreshold_lt_iff l (vecToPMF hp) W Λ).mp
      (hW (vecToPMF hp) (by simpa [inputExpectedCost, vecToPMF_apply_toReal hp] using hpg))
    exact ⟨U, hU, by simpa [symmStateCost, vecToPMF_apply_toReal hp] using hlt⟩
  choose U hU_mem hU_lt using hex
  let r : D → ℝ := fun p ↦ ((∑ x : X, ∑ s : S, p.1 x * (U p x s).toReal * l s) + Λ) / 2
  let O : D → Set (X → ℝ) := fun p ↦ {q | ∑ x : X, ∑ s : S, q x * (U p x s).toReal * l s < r p}
  have hD_cov : D ⊆ ⋃ p : D, O p := fun q hq ↦
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, by dsimp only [O, r, mem_ofPred_eq]; linarith [hU_lt ⟨q, hq⟩]⟩
  obtain ⟨t, ht⟩ := hD_comp.elim_finite_subcover O
    (fun _ ↦ isOpen_lt (by fun_prop) continuous_const) hD_cov
  by_cases hne : t.Nonempty
  · have hM_lt : t.sup' hne r < Λ := (Finset.sup'_lt_iff hne).mpr fun p _ ↦ by
      dsimp only [r]; linarith [hU_lt p]
    refine (iSup₂_le fun P hP ↦ ?_).trans_lt (EReal.coe_lt_coe_iff.mpr hM_lt)
    rcases Set.mem_iUnion₂.mp (ht ⟨pmfToVec_mem_probSimplex P, hP⟩) with ⟨p, hpt, hpO⟩
    exact (biInf_le (fun U' ↦ (symmStateCost l P U' : EReal)) (hU_mem p)).trans
      (EReal.coe_le_coe_iff.mpr ((le_of_lt hpO).trans (Finset.le_sup' r hpt)))
  · refine (iSup₂_le fun P hP ↦ ?_).trans_lt (EReal.bot_lt_coe Λ)
    rcases Set.mem_iUnion₂.mp (ht ⟨pmfToVec_mem_probSimplex P, hP⟩) with ⟨p, hpt, _⟩
    exact absurd ⟨p, hpt⟩ hne

/-- The input- and state-constrained partial-knowledge DoS channel set is semialgebraic. -/
theorem isSemialgebraic_avcConstrainedPartialDoSVecSet [Fintype X] [Finite Y] [Fintype S]
    (g : X → ℝ) (l : S → ℝ) (Γ Λ : ℝ) :
    TauCeti.IsSemialgebraic (avcToVec (Y := Y) '' avcConstrainedPartialDoSSet g l Γ Λ) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  let gPoly : MvPolynomial ((X × S × Y) ⊕ X) ℝ :=
    ∑ x : X, MvPolynomial.X (.inr x) * MvPolynomial.C (g x)
  let cPoly : MvPolynomial (((X × S × Y) ⊕ X) ⊕ (X × S)) ℝ :=
    ∑ x : X, ∑ s : S,
      MvPolynomial.X (.inl (.inr x)) * MvPolynomial.X (.inr (x, s)) * MvPolynomial.C (l s)
  let A := ((fun w : (X × S × Y) ⊕ X → ℝ ↦ w ∘ Sum.inr) ⁻¹' probSimplex X) ∩
    {w | MvPolynomial.eval w gPoly ≤ MvPolynomial.eval w (MvPolynomial.C Γ)}
  let C := (((fun z : ((X × S × Y) ⊕ X) ⊕ (X × S) → ℝ ↦ z ∘ Sum.inr) ⁻¹' symmKernelSimplex X S) ∩
      ((fun z ↦ z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹'
        {z' | MvPolynomial.eval z' (symmPoly X Y S) = 0})) ∩
    {z | MvPolynomial.eval z cPoly < MvPolynomial.eval z (MvPolynomial.C Λ)}
  let B := Aᶜ ∪ {w | ∃ u : X × S → ℝ, Sum.elim w u ∈ C}
  have hB : TauCeti.IsSemialgebraic B :=
    (((isSemialgebraic_probSimplex X).preimage_comp Sum.inr).inter
      (TauCeti.isSemialgebraic_eval_le gPoly (MvPolynomial.C Γ))).compl.union
      ((((isSemialgebraic_symmKernelSimplex.preimage_comp Sum.inr).inter
        ((TauCeti.isSemialgebraic_eval_eq_zero (symmPoly X Y S)).preimage_comp _))).inter
        (TauCeti.isSemialgebraic_eval_lt cPoly (MvPolynomial.C Λ))).setOf_exists_sumElim
  have h_eq : avcToVec (Y := Y) '' avcConstrainedPartialDoSSet g l Γ Λ =
      avcSimplex X Y S ∩ {t : X × S × Y → ℝ | ∀ p : X → ℝ, Sum.elim t p ∈ B} := by
    ext t
    simp only [mem_image, mem_avcConstrainedPartialDoSSet_iff, symmThreshold_lt_iff,
      mem_inter_iff, mem_ofPred_eq, B, mem_union, mem_compl_iff, ← imp_iff_not_or, A, C,
      mem_preimage, Sum.elim_comp_inr, gPoly, cPoly, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Sum.elim_inl, Sum.elim_inr]
    have hcomp : ∀ (p : X → ℝ) (u : X × S → ℝ),
        Sum.elim (Sum.elim t p) u ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr = Sum.elim t u :=
      fun _ _ ↦ funext fun x ↦ by cases x <;> rfl
    simp_rw [hcomp]
    constructor
    · rintro ⟨W, hW, rfl⟩
      refine ⟨avcToVec_mem_avcSimplex W, fun p ⟨hp, hg⟩ ↦ ?_⟩
      obtain ⟨U, hU, hlt⟩ := hW (vecToPMF hp)
        (by simpa [inputExpectedCost, vecToPMF_apply_toReal hp] using hg)
      exact ⟨kernelToVec U, ⟨kernelToVec_mem U, (eval_symmPoly_eq_zero_iff W U).mpr hU⟩,
        by simpa [symmStateCost, kernelToVec, vecToPMF_apply_toReal hp] using hlt⟩
    · rintro ⟨ht, hforall⟩
      refine ⟨vecToAVC ht, fun P hP ↦ ?_, avcToVec_vecToAVC ht⟩
      obtain ⟨u, ⟨hu, hpoly⟩, hlt⟩ := hforall (pmfToVec P) ⟨pmfToVec_mem_probSimplex P, hP⟩
      refine ⟨vecToKernel hu, mem_symmetrizerSet_iff.mpr fun x₁ x₂ y ↦ ?_,
        by simpa [symmStateCost, pmfToVec, vecToKernel_apply_toReal hu] using hlt⟩
      simpa [vecToAVC_apply_toReal ht, vecToKernel_apply_toReal hu] using
        (eval_symmPoly_eq_zero_iff_vec t u).mp hpoly x₁ x₂ y
  exact h_eq ▸ isSemialgebraic_avcSimplex.inter hB.setOf_forall_sumElim

/-- Maximum of the two expected state costs for a full-knowledge state-distribution pair
`U : (X × X → PMF S) × (X × X → PMF S)` under joint input-pair law `Q : PMF (X × X)` and state
cost `l : S → ℝ`. -/
def fullSymmPairCost [Fintype X] [Fintype S] (l : S → ℝ) (Q : PMF (X × X))
    (U : (X × X → PMF S) × (X × X → PMF S)) : ℝ :=
  max (∑ z : X × X, ∑ s : S, (Q z).toReal * (U.1 z s).toReal * l s)
    (∑ z : X × X, ∑ s : S, (Q z).toReal * (U.2 z s).toReal * l s)

/-- Full-knowledge state-cost threshold in `EReal`, equal to the infimum of `fullSymmPairCost l Q U`
over all `U ∈ fullSymmPairSet W`. -/
def fullSymmThreshold [Fintype X] [Fintype S] (l : S → ℝ) (Q : PMF (X × X))
    (W : AVC X Y S) : EReal :=
  ⨅ U ∈ fullSymmPairSet W, (fullSymmPairCost l Q U : EReal)

/-- Strict upper-bound characterization of `fullSymmThreshold l Q W`. -/
theorem fullSymmThreshold_lt_iff [Fintype X] [Fintype S] (l : S → ℝ) (Q : PMF (X × X))
    (W : AVC X Y S) (Λ : ℝ) :
    fullSymmThreshold l Q W < (Λ : EReal) ↔
      ∃ U ∈ fullSymmPairSet W, fullSymmPairCost l Q U < Λ := by
  simp only [fullSymmThreshold, iInf_lt_iff, EReal.coe_lt_coe_iff, exists_prop]

/-- Set of AVCs subject to full-knowledge DoS under input cost constraint `(g, Γ)` and state cost
constraint `(l, Λ)`. -/
def avcConstrainedFullDoSSet [Fintype X] [Fintype S] (g : X → ℝ) (l : S → ℝ) (Γ Λ : ℝ) :
    Set (AVC X Y S) :=
  {W | ∀ Q : PMF (X × X), inputExpectedCost g (Q.map Prod.fst) ≤ Γ →
    inputExpectedCost g (Q.map Prod.snd) ≤ Γ → fullSymmThreshold l Q W < (Λ : EReal)}

@[grind =]
theorem mem_avcConstrainedFullDoSSet_iff [Fintype X] [Fintype S] (g : X → ℝ) (l : S → ℝ)
    (Γ Λ : ℝ) {W : AVC X Y S} :
    W ∈ avcConstrainedFullDoSSet g l Γ Λ ↔
      ∀ Q : PMF (X × X), inputExpectedCost g (Q.map Prod.fst) ≤ Γ →
        inputExpectedCost g (Q.map Prod.snd) ≤ Γ → fullSymmThreshold l Q W < (Λ : EReal) := by
  exact Iff.rfl

private lemma inputExpectedCost_map_fst [Fintype X] (g : X → ℝ) (Q : PMF (X × X)) :
    inputExpectedCost g (Q.map Prod.fst) = ∑ z : X × X, (Q z).toReal * g z.1 := by
  rw [inputExpectedCost, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [PMF.map_fst_apply_fintype,
      ENNReal.toReal_sum (fun x' _ ↦ Q.apply_ne_top (x, x')), Finset.sum_mul]

private lemma inputExpectedCost_map_snd [Fintype X] (g : X → ℝ) (Q : PMF (X × X)) :
    inputExpectedCost g (Q.map Prod.snd) = ∑ z : X × X, (Q z).toReal * g z.2 := by
  rw [inputExpectedCost, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x' _ ↦ by
    rw [PMF.map_snd_apply_fintype,
      ENNReal.toReal_sum (fun x _ ↦ Q.apply_ne_top (x, x')), Finset.sum_mul]

/-- When the input and state constraints are inactive (`∀ x, g x ≤ Γ` and `∀ s, l s < Λ`),
`avcConstrainedFullDoSSet g l Γ Λ` reduces to the unconstrained full-knowledge DoS set of channels
with pairwise-intersecting output convex hulls. -/
theorem avcConstrainedFullDoSSet_eq_fullDoS_of_inactive [Fintype X] [Fintype S]
    {g : X → ℝ} {l : S → ℝ} {Γ Λ : ℝ}
    (hg : ∀ x : X, g x ≤ Γ) (hl : ∀ s : S, l s < Λ) :
    avcConstrainedFullDoSSet (Y := Y) g l Γ Λ =
      {W : AVC X Y S |
        ∀ x₁ x₂ : X, ¬ Disjoint (outputConvexHull W x₁) (outputConvexHull W x₂)} := by
  ext W; rw [mem_avcConstrainedFullDoSSet_iff, mem_ofPred_eq]; constructor
  · intro hW x₁ x₂
    let Q : PMF (X × X) := PMF.pure (x₁, x₂)
    have hpure : ∀ f : X × X → ℝ, ∑ z : X × X, (Q z).toReal * f z = f (x₁, x₂) := fun f ↦ by
      rw [Finset.sum_eq_single (x₁, x₂) (fun z _ hz ↦ by simp [Q, PMF.pure_apply, hz]) (by simp)]
      simp [Q]
    obtain ⟨U, hU, _⟩ := (fullSymmThreshold_lt_iff l Q W Λ).mp
      (hW Q (by rw [inputExpectedCost_map_fst, hpure]; exact hg x₁)
        (by rw [inputExpectedCost_map_snd, hpure]; exact hg x₂))
    exact (fullSymmPairSet_nonempty_iff W).mp ⟨U, hU⟩ x₁ x₂
  · intro hW Q _ _
    obtain ⟨U, hU⟩ := (fullSymmPairSet_nonempty_iff W).mpr hW
    rw [fullSymmThreshold_lt_iff]; refine ⟨U, hU, ?_⟩
    obtain ⟨z₀, _⟩ := Q.support_nonempty; obtain ⟨s₀, _⟩ := (U.1 z₀).support_nonempty
    have hS_ne : (Finset.univ : Finset S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
    obtain ⟨M, hM_ge, hM_lt⟩ : ∃ M : ℝ, (∀ s : S, l s ≤ M) ∧ M < Λ :=
      ⟨Finset.univ.sup' hS_ne l, fun s ↦ Finset.le_sup' l (Finset.mem_univ s),
        (Finset.sup'_lt_iff hS_ne).mpr fun s _ ↦ hl s⟩
    have hsum_le : ∀ V : X × X → PMF S,
        ∑ z : X × X, ∑ s : S, (Q z).toReal * (V z s).toReal * l s ≤ M := fun V ↦
      (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hM_ge s)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans_eq (by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; simp [PMF.sum_toReal_eq_one])
    exact max_lt ((hsum_le U.1).trans_lt hM_lt) ((hsum_le U.2).trans_lt hM_lt)

/-- The input- and state-constrained full-knowledge DoS channel set is semialgebraic. -/
theorem isSemialgebraic_avcConstrainedFullDoSVecSet [Fintype X] [Finite Y] [Fintype S]
    (g : X → ℝ) (l : S → ℝ) (Γ Λ : ℝ) :
    TauCeti.IsSemialgebraic (avcToVec (Y := Y) '' avcConstrainedFullDoSSet g l Γ Λ) := by
  let _ : Fintype Y := Fintype.ofFinite Y
  let W := (X × S × Y) ⊕ (X × X); let V := ((X × X) × S) ⊕ ((X × X) × S)
  let gPoly (π : X × X → X) : MvPolynomial W ℝ :=
    ∑ z : X × X, MvPolynomial.X (.inr z) * MvPolynomial.C (g (π z))
  let cPoly (ι : (X × X) × S → V) : MvPolynomial (W ⊕ V) ℝ :=
    ∑ z : X × X, ∑ s : S,
      MvPolynomial.X (.inl (.inr z)) * MvPolynomial.X (.inr (ι (z, s))) * MvPolynomial.C (l s)
  let A := (((fun w : W → ℝ ↦ w ∘ Sum.inr) ⁻¹' probSimplex (X × X)) ∩
      {w | MvPolynomial.eval w (gPoly Prod.fst) ≤ MvPolynomial.eval w (MvPolynomial.C Γ)}) ∩
    {w | MvPolynomial.eval w (gPoly Prod.snd) ≤ MvPolynomial.eval w (MvPolynomial.C Γ)}
  let C := (((((fun z : W ⊕ V → ℝ ↦ z ∘ (Sum.inr ∘ Sum.inl)) ⁻¹' symmKernelSimplex (X × X) S) ∩
      ((fun z ↦ z ∘ (Sum.inr ∘ Sum.inr)) ⁻¹' symmKernelSimplex (X × X) S)) ∩
      ((fun z ↦ z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹'
        {z' | MvPolynomial.eval z' (fullSymmPoly X Y S) = 0})) ∩
      {z | MvPolynomial.eval z (cPoly Sum.inl) < MvPolynomial.eval z (MvPolynomial.C Λ)}) ∩
    {z | MvPolynomial.eval z (cPoly Sum.inr) < MvPolynomial.eval z (MvPolynomial.C Λ)}
  let B := Aᶜ ∪ {w | ∃ u : V → ℝ, Sum.elim w u ∈ C}
  have hB : TauCeti.IsSemialgebraic B :=
    ((((isSemialgebraic_probSimplex (X × X)).preimage_comp Sum.inr).inter
      (TauCeti.isSemialgebraic_eval_le _ (MvPolynomial.C Γ))).inter
      (TauCeti.isSemialgebraic_eval_le _ (MvPolynomial.C Γ))).compl.union
      ((((((isSemialgebraic_symmKernelSimplex.preimage_comp (Sum.inr ∘ Sum.inl)).inter
        (isSemialgebraic_symmKernelSimplex.preimage_comp (Sum.inr ∘ Sum.inr))).inter
        ((TauCeti.isSemialgebraic_eval_eq_zero (fullSymmPoly X Y S)).preimage_comp _)).inter
        (TauCeti.isSemialgebraic_eval_lt _ (MvPolynomial.C Λ))).inter
        (TauCeti.isSemialgebraic_eval_lt _ (MvPolynomial.C Λ)))).setOf_exists_sumElim
  have h_eq : avcToVec (Y := Y) '' avcConstrainedFullDoSSet g l Γ Λ =
      avcSimplex X Y S ∩ {t : X × S × Y → ℝ | ∀ q : X × X → ℝ, Sum.elim t q ∈ B} := by
    ext t
    simp only [mem_image, mem_avcConstrainedFullDoSSet_iff, fullSymmThreshold_lt_iff,
      fullSymmPairCost, max_lt_iff, inputExpectedCost_map_fst, inputExpectedCost_map_snd,
      mem_inter_iff, mem_ofPred_eq, B, mem_union, mem_compl_iff, ← imp_iff_not_or, A, C, W, V,
      mem_preimage, Sum.elim_comp_inr, gPoly, cPoly, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Sum.elim_inl, Sum.elim_inr]
    simp_rw [show ∀ (q : X × X → ℝ) (u : ((X × X) × S) ⊕ ((X × X) × S) → ℝ),
        Sum.elim (Sum.elim t q) u ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr = Sum.elim t u from
        fun _ _ ↦ funext fun x ↦ by cases x <;> rfl,
      show ∀ (q : X × X → ℝ) (u : ((X × X) × S) ⊕ ((X × X) × S) → ℝ),
        Sum.elim (Sum.elim t q) u ∘ (Sum.inr ∘ Sum.inl) = u ∘ Sum.inl from fun _ _ ↦ rfl,
      show ∀ (q : X × X → ℝ) (u : ((X × X) × S) ⊕ ((X × X) × S) → ℝ),
        Sum.elim (Sum.elim t q) u ∘ (Sum.inr ∘ Sum.inr) = u ∘ Sum.inr from fun _ _ ↦ rfl]
    refine ⟨fun ⟨W₀, hW₀, h⟩ ↦ h ▸ ⟨avcToVec_mem_avcSimplex W₀, fun q ⟨⟨hq, hg₁⟩, hg₂⟩ ↦ ?_⟩,
      fun ⟨ht, hforall⟩ ↦ ⟨vecToAVC ht, fun Q hQ₁ hQ₂ ↦ ?_, avcToVec_vecToAVC ht⟩⟩
    · obtain ⟨⟨U₁, U₂⟩, hU, hlt₁, hlt₂⟩ := hW₀ (vecToPMF hq)
        (by simpa [vecToPMF_apply_toReal hq] using hg₁)
        (by simpa [vecToPMF_apply_toReal hq] using hg₂)
      exact ⟨Sum.elim (kernelToVec U₁) (kernelToVec U₂),
        ⟨⟨⟨kernelToVec_mem U₁, kernelToVec_mem U₂⟩,
          (eval_fullSymmPoly_eq_zero_iff_vec _ _).mpr (mem_fullSymmPairSet_iff_sum.mp hU)⟩,
          by simpa [kernelToVec, vecToPMF_apply_toReal hq] using hlt₁⟩,
        by simpa [kernelToVec, vecToPMF_apply_toReal hq] using hlt₂⟩
    · obtain ⟨u, ⟨⟨⟨hu₁, hu₂⟩, hpoly⟩, hlt₁⟩, hlt₂⟩ :=
        hforall (pmfToVec Q) ⟨⟨pmfToVec_mem_probSimplex Q, hQ₁⟩, hQ₂⟩
      refine ⟨(vecToKernel hu₁, vecToKernel hu₂),
        mem_fullSymmPairSet_iff_sum.mpr fun x₁ x₂ y ↦ ?_,
        by simpa [pmfToVec, vecToKernel_apply_toReal hu₁] using hlt₁,
        by simpa [pmfToVec, vecToKernel_apply_toReal hu₂] using hlt₂⟩
      simpa [vecToAVC_apply_toReal ht, vecToKernel_apply_toReal hu₁,
        vecToKernel_apply_toReal hu₂] using
        (eval_fullSymmPoly_eq_zero_iff_vec t u).mp hpoly x₁ x₂ y
  exact h_eq ▸ isSemialgebraic_avcSimplex.inter hB.setOf_forall_sumElim

end InputAndStateConstrainedDoS

/-! ### Concrete non-vacuity and two-kernel necessity on `Bool` -/

section BoolCounterexampleAndNonVacuity

/-- State-dependent binary AVC on `Bool` with output convex hulls `[0, 1/2]` at `false` and
`[1/2, 1]` at `true` (parametrized by the mass at `true`). Its hulls intersect at
`PMF.uniformFintype Bool` via distinct states (`true` vs `false`), while no single shared state
distribution equalizes the two input rows. -/
def asymmetricInterBoolAVC : AVC Bool Bool Bool
  | false, false => PMF.pure false
  | false, true  => PMF.uniformFintype Bool
  | true,  false => PMF.uniformFintype Bool
  | true,  true  => PMF.pure true

@[simp, grind =]
theorem asymmetricInterBoolAVC_apply (x s : Bool) :
    asymmetricInterBoolAVC x s = if x = s then PMF.pure x else PMF.uniformFintype Bool := by
  cases x <;> cases s <;> rfl

/-- `asymmetricInterBoolAVC` is symmetrizable (witnessed by `PMF.pure`). -/
theorem isSymmetrizable_asymmetricInterBoolAVC : IsSymmetrizable asymmetricInterBoolAVC :=
  isSymmetrizable_iff.mpr ⟨PMF.pure, mem_symmetrizerSet_iff_bind.mpr fun x₁ x₂ ↦ by
    cases x₁ <;> cases x₂ <;> simp [PMF.pure_bind]⟩

/-- `avcToVec asymmetricInterBoolAVC` belongs to `avcPartialDoSVecSet Bool Bool Bool`. -/
theorem asymmetricInterBoolAVC_mem_avcPartialDoSVecSet :
    avcToVec asymmetricInterBoolAVC ∈ avcPartialDoSVecSet Bool Bool Bool :=
  ⟨asymmetricInterBoolAVC, isSymmetrizable_asymmetricInterBoolAVC, rfl⟩

/-- `avcToVec asymmetricInterBoolAVC` belongs to `avcFullDoSVecSet Bool Bool Bool`. -/
theorem asymmetricInterBoolAVC_mem_avcFullDoSVecSet :
    avcToVec asymmetricInterBoolAVC ∈ avcFullDoSVecSet Bool Bool Bool :=
  ⟨asymmetricInterBoolAVC, fun x₁ x₂ ↦ Set.not_disjoint_iff.mpr
    (outputConvexHull_inter_nonempty_of_isSymmetrizable
      isSymmetrizable_asymmetricInterBoolAVC x₁ x₂), rfl⟩

/-- `asymmetricInterBoolAVC` has zero maximum-error capacity. -/
theorem avcMaxCapacity_asymmetricInterBoolAVC : avcMaxCapacity asymmetricInterBoolAVC = 0 :=
  avcMaxCapacity_eq_zero_of_isSymmetrizable isSymmetrizable_asymmetricInterBoolAVC

/-- No single state-distribution family `u : Bool × Bool → PMF Bool` simultaneously equalizes
`avgChannel asymmetricInterBoolAVC (u (x₁, x₂)) x₁` and
`avgChannel asymmetricInterBoolAVC (u (x₁, x₂)) x₂` for all `x₁, x₂ : Bool`, showing that two
independent state distributions are strictly necessary to characterize pairwise-intersecting
output convex hulls. -/
theorem asymmetricInterBoolAVC_not_single_kernel :
    ¬ ∃ u : Bool × Bool → PMF Bool, ∀ x₁ x₂ : Bool,
      avgChannel asymmetricInterBoolAVC (u (x₁, x₂)) x₁ =
        avgChannel asymmetricInterBoolAVC (u (x₁, x₂)) x₂ := by
  rintro ⟨u, hu⟩
  let q : PMF Bool := u (false, true)
  have htr := congrArg (fun p : PMF Bool ↦ (p true).toReal) (hu false true)
  rw [toReal_avgChannel_apply, toReal_avgChannel_apply, Fintype.sum_bool, Fintype.sum_bool] at htr
  simp only [asymmetricInterBoolAVC_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    PMF.pure_apply, ENNReal.toReal_zero, mul_zero, ENNReal.toReal_one, mul_one,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, add_zero] at htr
  have hsum : (q false).toReal + (q true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using q.sum_toReal_eq_one
  linarith

/-- Non-vacuity separation witness on `Bool`: there exist state-dependent binary AVCs lying inside
and outside both `avcPartialDoSVecSet Bool Bool Bool` and `avcFullDoSVecSet Bool Bool Bool`. -/
theorem exists_bool_avc_semialgebraic_separation :
    ∃ W₀ W₁ : AVC Bool Bool Bool,
      avcToVec W₀ ∈ avcPartialDoSVecSet Bool Bool Bool ∧
      avcToVec W₀ ∈ avcFullDoSVecSet Bool Bool Bool ∧
      avcToVec W₁ ∉ avcPartialDoSVecSet Bool Bool Bool ∧
      avcToVec W₁ ∉ avcFullDoSVecSet Bool Bool Bool :=
  ⟨asymmetricInterBoolAVC, noisySeparatedBoolAVC,
    asymmetricInterBoolAVC_mem_avcPartialDoSVecSet,
    asymmetricInterBoolAVC_mem_avcFullDoSVecSet,
    fun ⟨_, hSymm, hEq⟩ ↦ Set.not_disjoint_iff.mpr
      (outputConvexHull_inter_nonempty_of_isSymmetrizable
        (avcToVec_injective hEq ▸ hSymm) false true)
      disjoint_outputConvexHull_noisySeparatedBoolAVC,
    fun ⟨_, hFull, hEq⟩ ↦
      (avcToVec_injective hEq ▸ hFull) false true disjoint_outputConvexHull_noisySeparatedBoolAVC⟩

/-- Strict-inclusion witness on `Fin 3 × Bool → PMF Bool`: `nonSymmIntersectingAVC` belongs to
`avcFullDoSVecSet (Fin 3) Bool Bool` but not to `avcPartialDoSVecSet (Fin 3) Bool Bool`. -/
theorem exists_fin3_avc_fullDoS_not_partialDoS :
    ∃ W : AVC (Fin 3) Bool Bool,
      avcToVec W ∈ avcFullDoSVecSet (Fin 3) Bool Bool ∧
      avcToVec W ∉ avcPartialDoSVecSet (Fin 3) Bool Bool :=
  ⟨nonSymmIntersectingAVC,
    ⟨nonSymmIntersectingAVC, not_disjoint_outputConvexHull_nonSymmIntersectingAVC, rfl⟩,
    fun ⟨_, hSymm, hEq⟩ ↦
      not_isSymmetrizable_nonSymmIntersectingAVC (avcToVec_injective hEq ▸ hSymm)⟩

end BoolCounterexampleAndNonVacuity

end PaperLib.InformationTheory

end
