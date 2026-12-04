module

public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# General Complete Nevanlinna--Pick Kernels and Disk Factorizations

General (unnormalized) complete Nevanlinna--Pick kernels and spaces, rescaling and basepoint
invariance for positive semidefinite complete Nevanlinna--Pick kernels, closure of positive
semidefinite and complete Nevanlinna--Pick kernels on the open unit disc under pointwise limits
and countable sums, and countable holomorphic orthonormal-basis factorization of locally bounded
holomorphic positive semidefinite kernels on the open unit disc.

## Main declarations

- General complete Nevanlinna--Pick predicates (`PaperLib.RKHS`): `IsCompleteNPKernel`,
  `isCompleteNPKernel_def`, `isCompleteNPKernel_iff`,
  `IsCompleteNPKernel.posSemidef_scalarKernelMatrix`, `IsCompleteNPKernel.ne_zero`,
  `IsCompleteNPKernel.congr`, `isCompleteNPKernel_congr`, `IsCompleteNPSpace`,
  `isCompleteNPSpace_def`, `isCompleteNPSpace_iff`, `isCompleteNPSpace_of_kernel_eq`,
  `isCompleteNPSpace_ofKernel_scalarKernelMatrix`.
- Normalized vs. general kernels, rescaling, and basepoint invariance (`PaperLib.RKHS`):
  `IsNormalizedCompleteNPKernel.isCompleteNPKernel`, `IsCompleteNPKernel.mul_conj`,
  `isCompleteNPKernel_mul_conj`, `isCompleteNPKernel_of_mul_conj_eq`,
  `IsCompleteNPKernel.isNormalizedCompleteNPKernel_rescaled_of_hermitian`,
  `IsCompleteNPKernel.isNormalizedCompleteNPKernel_rescaled`,
  `IsCompleteNPKernel.posSemidef_at_of_hermitian`, `IsCompleteNPKernel.posSemidef_at`,
  `isCompleteNPKernel_iff_isNormalizedCompleteNPKernel`.
- Pointwise limits and sums (`PaperLib.RKHS`): `posSemidef_scalarKernelMatrix_of_tendsto`,
  `posSemidef_scalarKernelMatrix_tsum`, `isCompleteNPKernel_of_tendsto_disc_of_locallyBounded`,
  `isCompleteNPKernel_of_tendsto_disc`, `isNormalizedCompleteNPKernel_of_tendsto_disc`.
- Holomorphic RKHS countable orthonormal basis factorization (`PaperLib.RKHS`):
  `exists_countable_holomorphic_basis_of_posSemidef`.
-/

public noncomputable section

open Complex Filter Metric Set Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder

universe u

namespace PaperLib.RKHS

/-! ### General complete Nevanlinna--Pick kernels and spaces -/

section Definitions

/-- A complex kernel `k : X → X → ℂ` is a *(general) complete Nevanlinna--Pick kernel* if its
scalar kernel matrix is positive semidefinite, it is everywhere nonzero, and there exists a
basepoint `α : X` such that the normalized defect kernel
`(z, w) ↦ 1 - k z α * k α w / (k α α * k z w)` has a positive semidefinite scalar kernel
matrix. -/
def IsCompleteNPKernel {X : Type u} (k : X → X → ℂ) : Prop :=
  (scalarKernelMatrix k).PosSemidef ∧
    (∀ z w : X, k z w ≠ 0) ∧
    ∃ α : X, (scalarKernelMatrix (fun z w ↦ 1 - k z α * k α w / (k α α * k z w))).PosSemidef

/-- Definitional equation for `PaperLib.RKHS.IsCompleteNPKernel`. -/
theorem isCompleteNPKernel_def {X : Type u} (k : X → X → ℂ) :
    IsCompleteNPKernel k =
      ((scalarKernelMatrix k).PosSemidef ∧
        (∀ z w : X, k z w ≠ 0) ∧
        ∃ α : X,
          (scalarKernelMatrix
            (fun z w ↦ 1 - k z α * k α w / (k α α * k z w))).PosSemidef) := by
  rfl

/-- Characterization of `PaperLib.RKHS.IsCompleteNPKernel`. -/
theorem isCompleteNPKernel_iff {X : Type u} {k : X → X → ℂ} :
    IsCompleteNPKernel k ↔
      (scalarKernelMatrix k).PosSemidef ∧
        (∀ z w : X, k z w ≠ 0) ∧
        ∃ α : X,
          (scalarKernelMatrix
            (fun z w ↦ 1 - k z α * k α w / (k α α * k z w))).PosSemidef := by
  rfl

/-- A complete Nevanlinna--Pick kernel has a positive semidefinite scalar kernel matrix. -/
theorem IsCompleteNPKernel.posSemidef_scalarKernelMatrix {X : Type u} {k : X → X → ℂ}
    (hk : IsCompleteNPKernel k) : (scalarKernelMatrix k).PosSemidef :=
  hk.1

/-- A complete Nevanlinna--Pick kernel is everywhere nonzero. -/
theorem IsCompleteNPKernel.ne_zero {X : Type u} {k : X → X → ℂ}
    (hk : IsCompleteNPKernel k) (z w : X) : k z w ≠ 0 :=
  hk.2.1 z w

/-- Transfer `IsCompleteNPKernel` across pointwise equal kernels. -/
theorem IsCompleteNPKernel.congr {X : Type u} {k₁ k₂ : X → X → ℂ}
    (hk : IsCompleteNPKernel k₁) (h : ∀ z w, k₁ z w = k₂ z w) :
    IsCompleteNPKernel k₂ := by
  have hk_eq : k₁ = k₂ := funext fun z ↦ funext fun w ↦ h z w
  rwa [← hk_eq]

/-- Pointwise equal kernels have the same `IsCompleteNPKernel` property. -/
theorem isCompleteNPKernel_congr {X : Type u} {k₁ k₂ : X → X → ℂ}
    (h : ∀ z w, k₁ z w = k₂ z w) :
    IsCompleteNPKernel k₁ ↔ IsCompleteNPKernel k₂ :=
  ⟨fun hk ↦ hk.congr h, fun hk ↦ hk.congr fun z w ↦ (h z w).symm⟩

/-- A scalar reproducing kernel Hilbert space `H` over `X` is a *(general) complete
Nevanlinna--Pick space* if its scalar reproducing kernel `(z, w) ↦ _root_.RKHS.kernel H z w 1` is
a complete Nevanlinna--Pick kernel. -/
def IsCompleteNPSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type u} [_root_.RKHS ℂ H X ℂ] : Prop :=
  IsCompleteNPKernel (fun z w ↦ _root_.RKHS.kernel H z w 1)

/-- Definitional equation for `PaperLib.RKHS.IsCompleteNPSpace`. -/
theorem isCompleteNPSpace_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type u} [_root_.RKHS ℂ H X ℂ] :
    IsCompleteNPSpace H = IsCompleteNPKernel (fun z w ↦ _root_.RKHS.kernel H z w 1) := by
  rfl

/-- Characterization of `PaperLib.RKHS.IsCompleteNPSpace`. -/
theorem isCompleteNPSpace_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type u} [_root_.RKHS ℂ H X ℂ] :
    IsCompleteNPSpace H ↔ IsCompleteNPKernel (fun z w ↦ _root_.RKHS.kernel H z w 1) := by
  rfl

/-- If the scalar reproducing kernel of `H` agrees pointwise with a complete Nevanlinna--Pick
kernel `k`, then `H` is a complete Nevanlinna--Pick space. -/
theorem isCompleteNPSpace_of_kernel_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X : Type u} [_root_.RKHS ℂ H X ℂ] {k : X → X → ℂ}
    (hker : ∀ z w, _root_.RKHS.kernel H z w 1 = k z w) (hk : IsCompleteNPKernel k) :
    IsCompleteNPSpace H :=
  hk.congr fun z w ↦ (hker z w).symm

/-- `_root_.RKHS.OfKernel (scalarKernelMatrix k)` is a complete Nevanlinna--Pick space if and only
if `k` is a complete Nevanlinna--Pick kernel. -/
theorem isCompleteNPSpace_ofKernel_scalarKernelMatrix {X : Type u} {k : X → X → ℂ}
    [Fact (scalarKernelMatrix k).PosSemidef] :
    IsCompleteNPSpace (_root_.RKHS.OfKernel (scalarKernelMatrix k)) ↔ IsCompleteNPKernel k := by
  rw [isCompleteNPSpace_iff]
  exact isCompleteNPKernel_congr fun z w ↦ by
    simp [_root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]

end Definitions

/-! ### Normalized vs. general kernels, rescaling, and basepoint invariance -/

section BasepointInvariance

private lemma posSemidef_scalarKernelMatrix_of_eq_tsum {X : Type u} {ι : Type*}
    {f : ι → X → X → ℂ} {k : X → X → ℂ}
    (hf : ∀ i, (scalarKernelMatrix (f i)).PosSemidef)
    (hsum : ∀ z w : X, HasSum (fun i ↦ f i z w) (k z w)) :
    (scalarKernelMatrix k).PosSemidef := by
  classical
  rw [posSemidef_scalarKernelMatrix_iff]
  have heqk : Matrix.of k = k := by ext a b; simp
  rw [heqk, TauCeti.posSemidef_iff_finite_sum]
  have hfin : ∀ s : Finset ι, (scalarKernelMatrix (fun z w ↦ ∑ i ∈ s, f i z w)).PosSemidef := by
    intro s
    rw [posSemidef_scalarKernelMatrix_iff]
    have heq : Matrix.of (fun z w ↦ ∑ i ∈ s, f i z w) =
        ∑ i ∈ s, Matrix.of (fun z w ↦ f i z w) := by
      ext z w
      simp only [Matrix.of_apply, Matrix.sum_apply]
    rw [heq]
    exact Finset.sum_induction (fun i ↦ Matrix.of (fun z w ↦ f i z w)) Matrix.PosSemidef
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero
      fun i _ ↦ (posSemidef_scalarKernelMatrix_iff _).mp (hf i)
  refine ⟨fun a b ↦ ?_, ?_⟩
  · have h1 : Tendsto (fun s : Finset ι ↦ star (∑ i ∈ s, f i a b)) atTop (𝓝 (star (k a b))) :=
      continuous_star.continuousAt.tendsto.comp (hsum a b)
    have h2 : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, f i b a) atTop (𝓝 (k b a)) := hsum b a
    have heq : ∀ s : Finset ι, star (∑ i ∈ s, f i a b) = ∑ i ∈ s, f i b a := fun s ↦ by
      have hs := ((posSemidef_scalarKernelMatrix_iff _).mp (hfin s)).isHermitian.apply b a
      simpa only [Matrix.of_apply] using hs
    exact tendsto_nhds_unique h1 (h2.congr fun s ↦ (heq s).symm)
  · intro (κ : Type) _ v x
    let q : Finset ι → ℂ := fun s ↦ ∑ a, ∑ b, star (x a) * (∑ i ∈ s, f i (v a) (v b)) * x b
    let q0 : ℂ := ∑ a, ∑ b, star (x a) * k (v a) (v b) * x b
    have hq_nonneg : ∀ s, 0 ≤ q s := fun s ↦ by
      have hs := (posSemidef_scalarKernelMatrix_iff _).mp (hfin s)
      have heqs : Matrix.of (fun z w ↦ ∑ i ∈ s, f i z w) = fun z w ↦ ∑ i ∈ s, f i z w := by
        ext a b; simp
      rw [heqs] at hs
      exact (TauCeti.posSemidef_iff_finite_sum.mp hs).2 v x
    have hq_tend : Tendsto q atTop (𝓝 q0) := by
      have hsum_fin : ∀ (s : Finset κ) {f : κ → Finset ι → ℂ} {g : κ → ℂ},
          (∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) →
          Tendsto (fun t ↦ ∑ a ∈ s, f a t) atTop (𝓝 (∑ a ∈ s, g a)) := by
        intro s f g hf
        induction s using Finset.induction with
        | empty => simp
        | @insert a s has ih =>
          simp only [Finset.sum_insert has]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      refine hsum_fin (Finset.univ : Finset κ) fun a _ ↦ ?_
      refine hsum_fin (Finset.univ : Finset κ) fun b _ ↦ ?_
      exact ((hsum (v a) (v b)).const_mul (star (x a))).mul_const (x b)
    have hre : 0 ≤ q0.re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq_tend)
        (Eventually.of_forall fun s ↦ (Complex.nonneg_iff.mp (hq_nonneg s)).1)
    have him : q0.im = 0 :=
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hq_tend)
        (tendsto_const_nhds.congr fun s ↦ (Complex.nonneg_iff.mp (hq_nonneg s)).2)
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- Every normalized complete Nevanlinna--Pick kernel is a general complete Nevanlinna--Pick
kernel. -/
theorem IsNormalizedCompleteNPKernel.isCompleteNPKernel {X : Type u} {x₀ : X} {k : X → X → ℂ}
    (hk : IsNormalizedCompleteNPKernel x₀ k) : IsCompleteNPKernel k := by
  have hnorm := isNormalizedCompleteNPKernel_iff.mp hk
  obtain ⟨K, _, _, _, Q, _, hQlt, heq⟩ := hnorm
  have hpow : ∀ n : ℕ, (scalarKernelMatrix (fun z w : X ↦ ⟪Q w, Q z⟫_ℂ ^ n)).PosSemidef := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero] using
        posSemidef_scalarKernelMatrix_of_eq_inner (fun _ : X ↦ (1 : ℂ)) fun _ _ ↦ by simp
    | succ n ih =>
      rw [posSemidef_scalarKernelMatrix_iff] at ih ⊢
      have h1 : (Matrix.of (fun z w : X ↦ ⟪Q w, Q z⟫_ℂ)).PosSemidef := by
        rw [← posSemidef_scalarKernelMatrix_iff]
        exact posSemidef_scalarKernelMatrix_of_inner Q
      have heqM : Matrix.of (fun z w : X ↦ ⟪Q w, Q z⟫_ℂ ^ (n + 1)) =
          (Matrix.of fun z w ↦ ⟪Q w, Q z⟫_ℂ ^ n).hadamard
            (Matrix.of fun z w ↦ ⟪Q w, Q z⟫_ℂ) := by
        ext z w
        simp [Matrix.hadamard_apply, pow_succ]
      rw [heqM]
      exact ih.hadamard h1
  have hpsd_k : (scalarKernelMatrix k).PosSemidef := by
    refine posSemidef_scalarKernelMatrix_of_eq_tsum hpow fun z w ↦ ?_
    rw [heq z w]
    refine hasSum_geometric_of_norm_lt_one ?_
    have hprod : ‖Q w‖ * ‖Q z‖ < 1 := by
      nlinarith [norm_nonneg (Q w), norm_nonneg (Q z), hQlt w, hQlt z]
    exact (norm_inner_le_norm (Q w) (Q z)).trans_lt hprod
  refine ⟨hpsd_k, hk.ne_zero, x₀, ?_⟩
  refine posSemidef_scalarKernelMatrix_of_eq_inner Q fun z w ↦ ?_
  have hz : k z x₀ = 1 := hk.apply_right_zero z
  have hw : k x₀ w = 1 := hk.apply_left_zero w
  have h0 : k x₀ x₀ = 1 := hk.apply_zero
  rw [hz, hw, h0, mul_one, one_mul, heq z w, one_div, inv_inv, sub_sub_cancel]

/-- Rescaling a complete Nevanlinna--Pick kernel by a nowhere-vanishing gauge `δ : X → ℂ` via
`(z, w) ↦ δ z * star (δ w) * k z w` preserves the complete Nevanlinna--Pick property. -/
theorem IsCompleteNPKernel.mul_conj {X : Type u} {k : X → X → ℂ}
    (hk : IsCompleteNPKernel k) {δ : X → ℂ} (hδ : ∀ z : X, δ z ≠ 0) :
    IsCompleteNPKernel (fun z w ↦ δ z * star (δ w) * k z w) := by
  obtain ⟨hpsd_k, hne, α, hpsd⟩ := hk
  have hpsd_scaled : (scalarKernelMatrix (fun z w ↦ δ z * star (δ w) * k z w)).PosSemidef := by
    rw [posSemidef_scalarKernelMatrix_iff] at hpsd_k ⊢
    have h1 : (Matrix.of (fun z w : X ↦ δ z * star (δ w))).PosSemidef := by
      rw [← posSemidef_scalarKernelMatrix_iff]
      exact posSemidef_scalarKernelMatrix_of_eq_inner δ fun z w ↦ by
        simp [RCLike.inner_apply, RCLike.star_def]
    have heqM : Matrix.of (fun z w ↦ δ z * star (δ w) * k z w) =
        (Matrix.of fun z w ↦ δ z * star (δ w)).hadamard (Matrix.of k) := by
      ext z w
      rfl
    rw [heqM]
    exact h1.hadamard hpsd_k
  refine ⟨hpsd_scaled,
    fun z w ↦ mul_ne_zero (mul_ne_zero (hδ z) (star_ne_zero.mpr (hδ w))) (hne z w), α, ?_⟩
  have hratio : ∀ z w : X,
      1 - (δ z * star (δ α) * k z α) * (δ α * star (δ w) * k α w) /
        ((δ α * star (δ α) * k α α) * (δ z * star (δ w) * k z w)) =
      1 - k z α * k α w / (k α α * k z w) := fun z w ↦ by
    have hz := hδ z
    have hw := star_ne_zero.mpr (hδ w)
    have ha := hδ α
    have has := star_ne_zero.mpr (hδ α)
    field_simp [hz, hw, ha, has]
  simpa only [hratio] using hpsd

/-- Rescaling a kernel by a nowhere-vanishing gauge `δ : X → ℂ` preserves `IsCompleteNPKernel`
in both directions. -/
theorem isCompleteNPKernel_mul_conj {X : Type u} {k : X → X → ℂ} {δ : X → ℂ}
    (hδ : ∀ z : X, δ z ≠ 0) :
    IsCompleteNPKernel (fun z w ↦ δ z * star (δ w) * k z w) ↔ IsCompleteNPKernel k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_conj hδ⟩
  have hinv : ∀ z : X, (δ z)⁻¹ ≠ 0 := fun z ↦ inv_ne_zero (hδ z)
  refine (h.mul_conj hinv).congr fun z w ↦ ?_
  have hz := hδ z
  have hw := hδ w
  simp only [RCLike.star_def, map_inv₀]
  field_simp [hz, hw]

/-- A kernel `k'` gauge-equivalent to `k` via `k' z w = δ z * star (δ w) * k z w` with `δ`
nowhere zero is a complete Nevanlinna--Pick kernel if and only if `k` is. -/
theorem isCompleteNPKernel_of_mul_conj_eq {X : Type u} {k k' : X → X → ℂ} {δ : X → ℂ}
    (hδ : ∀ z : X, δ z ≠ 0) (heq : ∀ z w, k' z w = δ z * star (δ w) * k z w) :
    IsCompleteNPKernel k' ↔ IsCompleteNPKernel k :=
  (isCompleteNPKernel_congr heq).trans (isCompleteNPKernel_mul_conj hδ)

private lemma posSemidef_scalarKernelMatrix_transpose {X : Type u} {F : X → X → ℂ}
    (hF : (scalarKernelMatrix F).PosSemidef) :
    (scalarKernelMatrix (fun z w ↦ F w z)).PosSemidef := by
  classical
  rw [posSemidef_scalarKernelMatrix_iff] at hF ⊢
  have heqF : Matrix.of F = F := by ext a b; simp
  have heqFt : Matrix.of (fun z w ↦ F w z) = (fun z w ↦ F w z) := by ext a b; simp
  rw [heqF] at hF
  rw [heqFt, TauCeti.posSemidef_iff_finite_sum]
  obtain ⟨hH, hpos⟩ := TauCeti.posSemidef_iff_finite_sum.mp hF
  refine ⟨fun a b ↦ by simpa using hH b a, fun {ι : Type} _ v x ↦ ?_⟩
  have hq := hpos v (fun i ↦ star (x i))
  refine hq.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [star_star]
  ring

private lemma re_div_pos_of_hermitian {X : Type u} {k : X → X → ℂ}
    (hne : ∀ z w : X, k z w ≠ 0) (hHerm : ∀ z w : X, star (k z w) = k w z)
    (hpos : ∀ z : X, 0 < (k z z).re ∧ (k z z).im = 0) (z a : X) :
    0 < ((k z a * k a z) / (k a a * k z z)).re := by
  have haa : k a a = ((k a a).re : ℂ) := Complex.ext rfl (hpos a).2
  have hzz : k z z = ((k z z).re : ℂ) := Complex.ext rfl (hpos z).2
  have haz : k a z = star (k z a) := (hHerm z a).symm
  have hnorm : k z a * star (k z a) = ((‖k z a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hquot : (k z a * k a z) / (k a a * k z z) =
      ((‖k z a‖ ^ 2 / ((k a a).re * (k z z).re) : ℝ) : ℂ) := by
    rw [haa, hzz, haz, hnorm]
    push_cast
    rfl
  rw [hquot, Complex.ofReal_re]
  exact div_pos (pow_pos (norm_pos_iff.mpr (hne z a)) 2) (mul_pos (hpos a).1 (hpos z).1)

private lemma isNormalizedCompleteNPKernel_rescaled_of_posSemidef {X : Type u} {k : X → X → ℂ}
    (hne : ∀ z w : X, k z w ≠ 0) (hHerm : ∀ z w : X, star (k z w) = k w z)
    (hpos : ∀ z : X, 0 < (k z z).re ∧ (k z z).im = 0) (α : X)
    (hpsd : (scalarKernelMatrix (fun z w ↦ 1 - k z α * k α w / (k α α * k z w))).PosSemidef) :
    IsNormalizedCompleteNPKernel α (fun z w ↦ (k α α * k z w) / (k z α * k α w)) := by
  let F : X → X → ℂ := fun z w ↦ 1 - k z α * k α w / (k α α * k z w)
  have hFt : (scalarKernelMatrix (fun z w ↦ F w z)).PosSemidef :=
    posSemidef_scalarKernelMatrix_transpose hpsd
  have : Fact (scalarKernelMatrix (fun z w ↦ F w z)).PosSemidef := ⟨hFt⟩
  let K : Type u := _root_.RKHS.OfKernel (scalarKernelMatrix (fun z w ↦ F w z))
  let Q : X → K := fun z ↦ _root_.RKHS.kerFun K z 1
  have hinner : ∀ z w : X, ⟪Q w, Q z⟫_ℂ = F z w := fun z w ↦ by
    have hker : ⟪_root_.RKHS.kerFun K w 1, _root_.RKHS.kerFun K z 1⟫_ℂ =
        _root_.RKHS.kernel K w z 1 := by
      rw [_root_.RKHS.kerFun_inner, _root_.RKHS.kerFun_apply, RCLike.inner_apply,
        map_one (starRingEnd ℂ), mul_one]
    rw [show Q w = _root_.RKHS.kerFun K w 1 from rfl,
      show Q z = _root_.RKHS.kerFun K z 1 from rfl, hker]
    simp [K, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]
  rw [isNormalizedCompleteNPKernel_iff]
  refine ⟨K, inferInstance, inferInstance, inferInstance, Q, ?_, ?_, ?_⟩
  · have h0 : ⟪Q α, Q α⟫_ℂ = 0 := by
      rw [hinner α α]
      simp [F, hne α α]
    rw [inner_self_eq_zero] at h0
    exact h0
  · intro z
    have hq_sq : ((‖Q z‖ ^ 2 : ℝ) : ℂ) = 1 - k z α * k α z / (k α α * k z z) := by
      have h1 : ⟪Q z, Q z⟫_ℂ = ((‖Q z‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← h1, hinner z z]
    have hre : ‖Q z‖ ^ 2 = 1 - (k z α * k α z / (k α α * k z z)).re := by
      have h := congrArg Complex.re hq_sq
      rwa [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at h
    have hdiv_pos := re_div_pos_of_hermitian hne hHerm hpos z α
    have hsq_lt : ‖Q z‖ ^ 2 < 1 := by linarith
    nlinarith [norm_nonneg (Q z)]
  · intro z w
    rw [hinner z w]
    simp only [F, sub_sub_cancel, inv_div]

private lemma one_sub_mul_inv_eq {a b c : ℂ} (hb : b ≠ 0) (h : b - c = a) :
    1 - b⁻¹ * c = a / b := by
  field_simp [hb]
  linear_combination h

private lemma mobius_inner_identity {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {u x y : K} (hu : ‖u‖ < 1)
    (hx : 1 - ⟪u, x⟫_ℂ ≠ 0) (hy : 1 - ⟪y, u⟫_ℂ ≠ 0) :
    let P := (Submodule.span ℂ {u}).starProjection
    let s : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)
    let Φ : K → K := fun v ↦ (1 - ⟪u, v⟫_ℂ)⁻¹ • (u - P v - (s : ℂ) • (v - P v))
    Φ u = 0 ∧
      1 - ⟪Φ y, Φ x⟫_ℂ =
        ((1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) * (1 - ⟪y, x⟫_ℂ)) /
          ((1 - ⟪u, x⟫_ℂ) * (1 - ⟪y, u⟫_ℂ)) := by
  intro P s Φ
  have hs_nn : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hs_sq : (s : ℂ) ^ 2 = (1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) := by
    have h : s ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt hs_nn
    exact_mod_cast h
  have hPu : P u = u :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self u)
  have hΦu : Φ u = 0 := by simp [Φ, hPu]
  refine ⟨hΦu, ?_⟩
  let Qv : K → K := fun v ↦ v - P v
  have hQ_orth : ∀ v : K, Qv v ∈ (Submodule.span ℂ {u})ᗮ :=
    fun v ↦ Submodule.sub_starProjection_mem_orthogonal v
  have hP_mem : ∀ v : K, P v ∈ Submodule.span ℂ {u} :=
    fun v ↦ Submodule.starProjection_apply_mem _ v
  have h_u_mem : u ∈ Submodule.span ℂ {u} := Submodule.mem_span_singleton_self u
  have hPQ : ∀ v w : K, ⟪P v, Qv w⟫_ℂ = 0 := fun v w ↦
    Submodule.inner_right_of_mem_orthogonal (hP_mem v) (hQ_orth w)
  have hQP : ∀ v w : K, ⟪Qv v, P w⟫_ℂ = 0 := fun v w ↦
    Submodule.inner_left_of_mem_orthogonal (hP_mem w) (hQ_orth v)
  have huQ : ∀ v : K, ⟪u, Qv v⟫_ℂ = 0 := fun v ↦
    Submodule.inner_right_of_mem_orthogonal h_u_mem (hQ_orth v)
  have hQu : ∀ v : K, ⟪Qv v, u⟫_ℂ = 0 := fun v ↦
    Submodule.inner_left_of_mem_orthogonal h_u_mem (hQ_orth v)
  have huP : ∀ v : K, ⟪u, P v⟫_ℂ = ⟪u, v⟫_ℂ := fun v ↦ by
    calc ⟪u, P v⟫_ℂ = ⟪u, P v⟫_ℂ + ⟪u, Qv v⟫_ℂ := by rw [huQ v, add_zero]
      _ = ⟪u, P v + Qv v⟫_ℂ := (inner_add_right u (P v) (Qv v)).symm
      _ = ⟪u, v⟫_ℂ := by simp [Qv]
  have hPu_left : ∀ v : K, ⟪P v, u⟫_ℂ = ⟪v, u⟫_ℂ := fun v ↦ by
    calc ⟪P v, u⟫_ℂ = ⟪P v, u⟫_ℂ + ⟪Qv v, u⟫_ℂ := by rw [hQu v, add_zero]
      _ = ⟪P v + Qv v, u⟫_ℂ := (inner_add_left (P v) (Qv v) u).symm
      _ = ⟪v, u⟫_ℂ := by simp [Qv]
  have h_split : ⟪y, x⟫_ℂ = ⟪P y, P x⟫_ℂ + ⟪Qv y, Qv x⟫_ℂ := by
    have hxy : x = P x + Qv x := by simp [Qv]
    have hyx : y = P y + Qv y := by simp [Qv]
    conv_lhs => rw [hyx, hxy]
    rw [inner_add_left, inner_add_right, inner_add_right, hPQ, hQP, add_zero, zero_add]
  have h_num_split :
      ⟪u - P y - (s : ℂ) • Qv y, u - P x - (s : ℂ) • Qv x⟫_ℂ =
        ⟪u - P y, u - P x⟫_ℂ + (1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) * ⟪Qv y, Qv x⟫_ℂ := by
    have h1 : ⟪u - P y, (s : ℂ) • Qv x⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_sub_left, huQ, hPQ, sub_zero, mul_zero]
    have h2 : ⟪(s : ℂ) • Qv y, u - P x⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_sub_right, hQu, hQP, sub_zero, mul_zero]
    have h3 : ⟪(s : ℂ) • Qv y, (s : ℂ) • Qv x⟫_ℂ =
        (1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) * ⟪Qv y, Qv x⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← sq, hs_sq]
    have hA : ⟪u - P y, u - P x - (s : ℂ) • Qv x⟫_ℂ = ⟪u - P y, u - P x⟫_ℂ := by
      rw [inner_sub_right, h1, sub_zero]
    have hB : ⟪(s : ℂ) • Qv y, u - P x - (s : ℂ) • Qv x⟫_ℂ =
        -((1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) * ⟪Qv y, Qv x⟫_ℂ) := by
      rw [inner_sub_right, h2, zero_sub, h3]
    rw [inner_sub_left, hA, hB, sub_neg_eq_add]
  have h_span_term :
      (1 - ⟪u, x⟫_ℂ) * (1 - ⟪y, u⟫_ℂ) - ⟪u - P y, u - P x⟫_ℂ =
        (1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) * (1 - ⟪P y, P x⟫_ℂ) := by
    have huu : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h_diff : ⟪u - P y, u - P x⟫_ℂ =
        ((‖u‖ ^ 2 : ℝ) : ℂ) - ⟪u, x⟫_ℂ - ⟪y, u⟫_ℂ + ⟪P y, P x⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, huu, huP, hPu_left]
      ring
    by_cases hu0 : u = 0
    · subst hu0
      simp [P]
    · have hu_norm_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
      have hPx : P x = (⟪u, x⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u :=
        Submodule.starProjection_singleton ℂ x
      have hPy : P y = (⟪u, y⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u :=
        Submodule.starProjection_singleton ℂ y
      have hPP : ⟪P y, P x⟫_ℂ = (⟪y, u⟫_ℂ * ⟪u, x⟫_ℂ) / ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [hPy, hPx, inner_smul_left, inner_smul_right, huu, map_div₀,
          Complex.conj_ofReal, inner_conj_symm]
        field_simp [hu_norm_sq]
      rw [h_diff, hPP]
      field_simp [hu_norm_sq]
      ring
  have hΦ_inner :
      ⟪Φ y, Φ x⟫_ℂ =
        ((1 - ⟪u, x⟫_ℂ) * (1 - ⟪y, u⟫_ℂ))⁻¹ *
          ⟪u - P y - (s : ℂ) • Qv y, u - P x - (s : ℂ) • Qv x⟫_ℂ := by
    simp only [Φ, Qv, inner_smul_left, inner_smul_right, map_inv₀, map_sub,
      map_one, inner_conj_symm]
    rw [← mul_assoc]
    congr 1
    rw [← mul_inv, mul_comm (1 - ⟪u, x⟫_ℂ) (1 - ⟪y, u⟫_ℂ)]
  rw [hΦ_inner, h_num_split]
  refine one_sub_mul_inv_eq (mul_ne_zero hx hy) ?_
  linear_combination h_span_term + (1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) * h_split

private lemma isHermitian_and_pos_diag_of_posSemidef {X : Type u} {k : X → X → ℂ}
    (hne : ∀ z w : X, k z w ≠ 0) (hpsd : (scalarKernelMatrix k).PosSemidef) :
    (∀ z w : X, star (k z w) = k w z) ∧ ∀ z : X, 0 < (k z z).re ∧ (k z z).im = 0 := by
  rw [posSemidef_scalarKernelMatrix_iff] at hpsd
  refine ⟨fun z w ↦ hpsd.isHermitian.apply w z, fun z ↦ ?_⟩
  have hdiag : 0 ≤ k z z := by simpa using hpsd.diag_nonneg (i := z)
  rw [Complex.nonneg_iff] at hdiag
  refine ⟨lt_of_le_of_ne hdiag.1 ?_, hdiag.2.symm⟩
  intro hre
  exact hne z z (Complex.ext hre.symm hdiag.2.symm)

/-- If `k` is a Hermitian complete Nevanlinna--Pick kernel with strictly positive real diagonal
entries, then for *every* basepoint `β : X` the rescaled kernel
`(z, w) ↦ (k β β * k z w) / (k z β * k β w)` is a normalized complete Nevanlinna--Pick kernel
at `β`. -/
theorem IsCompleteNPKernel.isNormalizedCompleteNPKernel_rescaled_of_hermitian {X : Type u}
    {k : X → X → ℂ} (hk : IsCompleteNPKernel k)
    (hHerm : ∀ z w : X, star (k z w) = k w z)
    (hpos : ∀ z : X, 0 < (k z z).re ∧ (k z z).im = 0) (β : X) :
    IsNormalizedCompleteNPKernel β (fun z w ↦ (k β β * k z w) / (k z β * k β w)) := by
  obtain ⟨_, hne, α, hpsd⟩ := hk
  have hres := isNormalizedCompleteNPKernel_rescaled_of_posSemidef hne hHerm hpos α hpsd
  rw [isNormalizedCompleteNPKernel_iff] at hres ⊢
  obtain ⟨K, instN, instI, instC, Q, _, hQlt, heq_Q⟩ := hres
  have hne_Q : ∀ z w : X, 1 - ⟪Q w, Q z⟫_ℂ ≠ 0 := fun z w h ↦ by
    have hprod : ‖Q w‖ * ‖Q z‖ < 1 := by
      nlinarith [norm_nonneg (Q w), norm_nonneg (Q z), hQlt w, hQlt z]
    have hlt : ‖⟪Q w, Q z⟫_ℂ‖ < 1 := (norm_inner_le_norm (Q w) (Q z)).trans_lt hprod
    have h1 : ⟪Q w, Q z⟫_ℂ = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  let u : K := Q β
  have hu_lt_one : ‖u‖ < 1 := hQlt β
  let P := (Submodule.span ℂ {u}).starProjection
  let s : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)
  let Φ : X → K := fun z ↦ (1 - ⟪u, Q z⟫_ℂ)⁻¹ • (u - P (Q z) - (s : ℂ) • (Q z - P (Q z)))
  have h1_Φ : ∀ z w : X, 1 - ⟪Φ w, Φ z⟫_ℂ = (k z β * k β w) / (k β β * k z w) := by
    intro z w
    have hid := (mobius_inner_identity hu_lt_one (hne_Q z β) (hne_Q β w)).2
    rw [show 1 - ⟪Φ w, Φ z⟫_ℂ = _ from hid]
    have hbb := heq_Q β β
    have hzw := heq_Q z w
    have hzb := heq_Q z β
    have hbw := heq_Q β w
    have hu_inner : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h1_u2 : 1 - ((‖u‖ ^ 2 : ℝ) : ℂ) = (k β α * k α β) / (k α α * k β β) := by
      have := congrArg Inv.inv hbb
      rw [inv_div, inv_inv, show Q β = u from rfl, hu_inner] at this
      exact this.symm
    have h1_zw : 1 - ⟪Q w, Q z⟫_ℂ = (k z α * k α w) / (k α α * k z w) := by
      have := congrArg Inv.inv hzw
      rw [inv_div, inv_inv] at this
      exact this.symm
    have h1_zb : 1 - ⟪u, Q z⟫_ℂ = (k z α * k α β) / (k α α * k z β) := by
      have := congrArg Inv.inv hzb
      rw [inv_div, inv_inv, show Q β = u from rfl] at this
      exact this.symm
    have h1_bw : 1 - ⟪Q w, u⟫_ℂ = (k β α * k α w) / (k α α * k β w) := by
      have := congrArg Inv.inv hbw
      rw [inv_div, inv_inv, show Q β = u from rfl] at this
      exact this.symm
    rw [h1_u2, h1_zw, h1_zb, h1_bw]
    have haa := hne α α
    have hbb' := hne β β
    have hzw' := hne z w
    have hzb' := hne z β
    have hbw' := hne β w
    have hza' := hne z α
    have haw' := hne α w
    have hba' := hne β α
    have hab' := hne α β
    field_simp [haa, hbb', hzw', hzb', hbw', hza', haw', hba', hab']
  refine ⟨K, instN, instI, instC, Φ, ?_, ?_, ?_⟩
  · exact (mobius_inner_identity hu_lt_one (hne_Q β β) (hne_Q β β)).1
  · intro z
    have h1_sub : ((1 - ‖Φ z‖ ^ 2 : ℝ) : ℂ) = (k z β * k β z) / (k β β * k z z) := by
      have hΦ_inner : ⟪Φ z, Φ z⟫_ℂ = ((‖Φ z‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← h1_Φ z z, hΦ_inner]
      push_cast
      rfl
    have hre : 1 - ‖Φ z‖ ^ 2 = ((k z β * k β z) / (k β β * k z z)).re := by
      have h := congrArg Complex.re h1_sub
      rwa [Complex.ofReal_re] at h
    have hdiv_pos := re_div_pos_of_hermitian hne hHerm hpos z β
    have hsq_lt : ‖Φ z‖ ^ 2 < 1 := by linarith
    nlinarith [norm_nonneg (Φ z)]
  · intro z w
    rw [h1_Φ z w, inv_div]

/-- **Basepoint invariance (normalized rescaled form)**: if `k` is a positive semidefinite
complete Nevanlinna--Pick kernel on `X`, then for *every* basepoint `β : X` the rescaled kernel
`(z, w) ↦ (k β β * k z w) / (k z β * k β w)` is a normalized complete Nevanlinna--Pick kernel
at `β`. -/
theorem IsCompleteNPKernel.isNormalizedCompleteNPKernel_rescaled {X : Type u} {k : X → X → ℂ}
    (hk : IsCompleteNPKernel k) (hpsd : (scalarKernelMatrix k).PosSemidef) (β : X) :
    IsNormalizedCompleteNPKernel β (fun z w ↦ (k β β * k z w) / (k z β * k β w)) :=
  let ⟨hHerm, hpos⟩ := isHermitian_and_pos_diag_of_posSemidef hk.ne_zero hpsd
  hk.isNormalizedCompleteNPKernel_rescaled_of_hermitian hHerm hpos β

/-- **Basepoint invariance (matrix positivity form)** for Hermitian kernels with positive real
diagonal: if `IsCompleteNPKernel k`, then for *every* basepoint `β : X`, the defect kernel
`(z, w) ↦ 1 - k z β * k β w / (k β β * k z w)` has a positive semidefinite scalar kernel
matrix. -/
theorem IsCompleteNPKernel.posSemidef_at_of_hermitian {X : Type u} {k : X → X → ℂ}
    (hk : IsCompleteNPKernel k) (hHerm : ∀ z w : X, star (k z w) = k w z)
    (hpos : ∀ z : X, 0 < (k z z).re ∧ (k z z).im = 0) (β : X) :
    (scalarKernelMatrix (fun z w ↦ 1 - k z β * k β w / (k β β * k z w))).PosSemidef := by
  have hres := hk.isNormalizedCompleteNPKernel_rescaled_of_hermitian hHerm hpos β
  rw [isNormalizedCompleteNPKernel_iff] at hres
  obtain ⟨K, _, _, _, Q, _, _, heq⟩ := hres
  refine posSemidef_scalarKernelMatrix_of_eq_inner Q fun z w ↦ ?_
  have h := congrArg Inv.inv (heq z w)
  rw [inv_div, inv_inv] at h
  rw [h, sub_sub_cancel]

/-- **Basepoint invariance**: if `k` is a complete Nevanlinna--Pick kernel and
`scalarKernelMatrix k` is positive semidefinite, then for *every* basepoint `β : X`,
`(scalarKernelMatrix (fun z w ↦ 1 - k z β * k β w / (k β β * k z w))).PosSemidef`. -/
theorem IsCompleteNPKernel.posSemidef_at {X : Type u} {k : X → X → ℂ}
    (hk : IsCompleteNPKernel k) (hpsd : (scalarKernelMatrix k).PosSemidef) (β : X) :
    (scalarKernelMatrix (fun z w ↦ 1 - k z β * k β w / (k β β * k z w))).PosSemidef :=
  let ⟨hHerm, hpos⟩ := isHermitian_and_pos_diag_of_posSemidef hk.ne_zero hpsd
  hk.posSemidef_at_of_hermitian hHerm hpos β

/-- Equivalence between general and normalized complete Nevanlinna--Pick kernels for positive
semidefinite kernels normalized at `x₀` (`k x₀ w = 1` and `k z x₀ = 1`). -/
theorem isCompleteNPKernel_iff_isNormalizedCompleteNPKernel {X : Type u} {x₀ : X}
    {k : X → X → ℂ} (hpsd : (scalarKernelMatrix k).PosSemidef)
    (hl : ∀ w : X, k x₀ w = 1) (hr : ∀ z : X, k z x₀ = 1) :
    IsCompleteNPKernel k ↔ IsNormalizedCompleteNPKernel x₀ k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ IsNormalizedCompleteNPKernel.isCompleteNPKernel hk⟩
  refine (hk.isNormalizedCompleteNPKernel_rescaled hpsd x₀).congr fun z w ↦ ?_
  simp [hl, hr]

end BasepointInvariance

/-! ### Pointwise limits and countable sums of PSD and complete NP kernels -/

section LimitsAndSums

private lemma tendsto_finset_sum_of_tendsto {ι κ : Type*} {l : Filter ι}
    (s : Finset κ) {f : κ → ι → ℂ} {g : κ → ℂ}
    (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- A pointwise limit of positive semidefinite scalar kernel matrices is positive semidefinite. -/
theorem posSemidef_scalarKernelMatrix_of_tendsto {X : Type u} {ι : Type*} {l : Filter ι}
    [l.NeBot] {k_n : ι → X → X → ℂ} {k : X → X → ℂ}
    (hk_n : ∀ i, (scalarKernelMatrix (k_n i)).PosSemidef)
    (htend : ∀ z w : X, Tendsto (fun i ↦ k_n i z w) l (𝓝 (k z w))) :
    (scalarKernelMatrix k).PosSemidef := by
  classical
  rw [posSemidef_scalarKernelMatrix_iff]
  have heqk : Matrix.of k = k := by ext a b; simp
  rw [heqk, TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun a b ↦ ?_, ?_⟩
  · have h1 : Tendsto (fun i ↦ star (k_n i a b)) l (𝓝 (star (k a b))) :=
      continuous_star.continuousAt.tendsto.comp (htend a b)
    have h2 : Tendsto (fun i ↦ k_n i b a) l (𝓝 (k b a)) := htend b a
    have heq : ∀ i, star (k_n i a b) = k_n i b a := fun i ↦
      ((posSemidef_scalarKernelMatrix_iff _).mp (hk_n i)).isHermitian.apply b a
    exact tendsto_nhds_unique h1 (h2.congr fun i ↦ (heq i).symm)
  · intro (κ : Type) _ v x
    let q : ι → ℂ := fun i ↦ ∑ a, ∑ b, star (x a) * k_n i (v a) (v b) * x b
    let q0 : ℂ := ∑ a, ∑ b, star (x a) * k (v a) (v b) * x b
    have hq_nonneg : ∀ i, 0 ≤ q i := fun i ↦ by
      have hi := (posSemidef_scalarKernelMatrix_iff _).mp (hk_n i)
      have heqi : Matrix.of (k_n i) = k_n i := by ext a b; simp
      rw [heqi] at hi
      exact (TauCeti.posSemidef_iff_finite_sum.mp hi).2 v x
    have hq_tend : Tendsto q l (𝓝 q0) := by
      refine tendsto_finset_sum_of_tendsto (Finset.univ : Finset κ) fun a _ ↦ ?_
      refine tendsto_finset_sum_of_tendsto (Finset.univ : Finset κ) fun b _ ↦ ?_
      exact ((htend (v a) (v b)).const_mul (star (x a))).mul_const (x b)
    have hre : 0 ≤ q0.re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq_tend)
        (Eventually.of_forall fun i ↦ (Complex.nonneg_iff.mp (hq_nonneg i)).1)
    have him : q0.im = 0 :=
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hq_tend)
        (tendsto_const_nhds.congr fun i ↦ (Complex.nonneg_iff.mp (hq_nonneg i)).2)
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- A pointwise unconditionally convergent sum of positive semidefinite scalar kernel matrices is
positive semidefinite. -/
theorem posSemidef_scalarKernelMatrix_tsum {X : Type u} {ι : Type*}
    {f : ι → X → X → ℂ} {k : X → X → ℂ}
    (hf : ∀ i, (scalarKernelMatrix (f i)).PosSemidef)
    (hsum : ∀ z w : X, HasSum (fun i ↦ f i z w) (k z w)) :
    (scalarKernelMatrix k).PosSemidef := by
  refine posSemidef_scalarKernelMatrix_of_tendsto (l := atTop)
    (k_n := fun s : Finset ι ↦ fun z w ↦ ∑ i ∈ s, f i z w) (fun s ↦ ?_) hsum
  rw [posSemidef_scalarKernelMatrix_iff]
  have heq : Matrix.of (fun z w ↦ ∑ i ∈ s, f i z w) =
      ∑ i ∈ s, Matrix.of (fun z w ↦ f i z w) := by
    ext z w
    simp only [Matrix.of_apply, Matrix.sum_apply]
  rw [heq]
  exact Finset.sum_induction (fun i ↦ Matrix.of (fun z w ↦ f i z w)) Matrix.PosSemidef
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero
    fun i _ ↦ (posSemidef_scalarKernelMatrix_iff _).mp (hf i)

/-- **Limit closure of complete Nevanlinna--Pick kernels on the unit disc (general locally
bounded form)**: a pointwise limit of holomorphic, positive semidefinite, complete
Nevanlinna--Pick kernels `k_n` normalized at `0` (`k_n n z 0 = 1`) whose diagonals are uniformly
bounded on compact subsets of the open unit disc `Metric.ball (0 : ℂ) 1` is again a complete
Nevanlinna--Pick kernel on `Metric.ball (0 : ℂ) 1`. -/
theorem isCompleteNPKernel_of_tendsto_disc_of_locallyBounded
    {k_n : ℕ → ℂ → ℂ → ℂ} {k : ℂ → ℂ → ℂ}
    (hhol : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun z ↦ k_n n z w) (Metric.ball (0 : ℂ) 1))
    (hpsd_n : ∀ n : ℕ,
      (scalarKernelMatrix (fun z w : Metric.ball (0 : ℂ) 1 ↦ k_n n z.1 w.1)).PosSemidef)
    (hnorm_n : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, k_n n z 0 = 1)
    (hbdd : ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K →
      ∃ C : ℝ, ∀ n : ℕ, ∀ z ∈ K, ‖k_n n z z‖ ≤ C)
    (hcnp_n : ∀ n : ℕ, IsCompleteNPKernel (fun z w : Metric.ball (0 : ℂ) 1 ↦ k_n n z.1 w.1))
    (htend : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ k_n n z w) atTop (𝓝 (k z w))) :
    IsCompleteNPKernel (fun z w : Metric.ball (0 : ℂ) 1 ↦ k z.1 w.1) := by
  let Ω : Set ℂ := Metric.ball (0 : ℂ) 1
  have hpsd_lim : (scalarKernelMatrix (fun z w : Ω ↦ k z.1 w.1)).PosSemidef :=
    posSemidef_scalarKernelMatrix_of_tendsto hpsd_n fun z w ↦ htend z.1 z.2 w.1 w.2
  have hHerm_lim : ∀ z ∈ Ω, ∀ w ∈ Ω, star (k z w) = k w z := fun z hz w hw ↦
    ((posSemidef_scalarKernelMatrix_iff _).mp hpsd_lim).isHermitian.apply ⟨w, hw⟩ ⟨z, hz⟩
  have hk_zero_right : ∀ z ∈ Ω, k z 0 = 1 := fun z hz ↦
    tendsto_nhds_unique (htend z hz 0 (Metric.mem_ball_self zero_lt_one))
      (tendsto_const_nhds.congr fun n ↦ (hnorm_n n z hz).symm)
  have hk_zero_left : ∀ w ∈ Ω, k 0 w = 1 := fun w hw ↦ by
    have h := hHerm_lim 0 (Metric.mem_ball_self zero_lt_one) w hw
    rw [hk_zero_right w hw] at h
    simpa using congrArg star h
  have hcs_n : ∀ n, ∀ z ∈ Ω, ∀ w ∈ Ω, ‖k_n n z w‖ ^ 2 ≤ ‖k_n n z z‖ * ‖k_n n w w‖ := by
    intro n z hz w hw
    have : Fact (scalarKernelMatrix (fun a b : Ω ↦ k_n n a.1 b.1)).PosSemidef := ⟨hpsd_n n⟩
    let Hn := _root_.RKHS.OfKernel (scalarKernelMatrix (fun a b : Ω ↦ k_n n a.1 b.1))
    have hle := _root_.RKHS.norm_kernel_sq_le Hn ⟨z, hz⟩ ⟨w, hw⟩
    have hnorm_op : ∀ a b : Ω, ‖_root_.RKHS.kernel Hn a b‖ = ‖k_n n a.1 b.1‖ := fun a b ↦ by
      simp [Hn, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply, norm_smul]
    simpa only [hnorm_op] using hle
  have hne_lim : ∀ z w : Ω, k z.1 w.1 ≠ 0 := by
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    let F : ℕ → ℂ → ℂ := fun n ζ ↦ k_n n ζ w
    have hlb : TauCeti.IsLocallyBoundedOn F Ω := by
      rw [TauCeti.isLocallyBoundedOn_def]
      intro K hKΩ hK
      obtain ⟨Cw, hCw⟩ := hbdd {w} (singleton_subset_iff.mpr hw) isCompact_singleton
      obtain ⟨CK, hCK⟩ := hbdd K hKΩ hK
      have hCw' : ∀ n, ‖k_n n w w‖ ≤ max Cw 0 := fun n ↦
        (hCw n w (mem_singleton w)).trans (le_max_left _ _)
      have hCK' : ∀ n, ∀ ζ ∈ K, ‖k_n n ζ ζ‖ ≤ max CK 0 := fun n ζ hζ ↦
        (hCK n ζ hζ).trans (le_max_left _ _)
      refine ⟨Real.sqrt (max CK 0 * max Cw 0), fun n ζ hζ ↦ ?_⟩
      have hsq : ‖F n ζ‖ ^ 2 ≤ max CK 0 * max Cw 0 := by
        calc ‖F n ζ‖ ^ 2 ≤ ‖k_n n ζ ζ‖ * ‖k_n n w w‖ := hcs_n n ζ (hKΩ hζ) w hw
          _ ≤ max CK 0 * max Cw 0 :=
            mul_le_mul (hCK' n ζ hζ) (hCw' n) (norm_nonneg _) (le_max_right _ _)
      exact Real.le_sqrt_of_sq_le hsq
    obtain ⟨φ, g, hφ, _, hconv⟩ := TauCeti.montel Metric.isOpen_ball (fun n ↦ hhol n w hw) hlb
    have hg_eq : ∀ ζ ∈ Ω, g ζ = k ζ w := fun ζ hζ ↦
      tendsto_nhds_unique (hconv.tendsto_at hζ)
        ((htend ζ hζ w hw).comp hφ.tendsto_atTop)
    have hhurw := TauCeti.hurwitz Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun n ↦ hhol (φ n) w hw) hconv
      (Frequently.of_forall fun n ζ hζ ↦ (hcnp_n (φ n)).ne_zero ⟨ζ, hζ⟩ ⟨w, hw⟩)
    rcases hhurw with hnz | hall0
    · rw [← hg_eq z hz]
      exact hnz z hz
    · exfalso
      have h0 : g 0 = 0 := hall0 0 (Metric.mem_ball_self zero_lt_one)
      rw [hg_eq 0 (Metric.mem_ball_self zero_lt_one), hk_zero_left w hw] at h0
      exact one_ne_zero h0
  refine ⟨hpsd_lim, hne_lim, ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  refine posSemidef_scalarKernelMatrix_of_tendsto (l := atTop)
    (k_n := fun n : ℕ ↦ fun a b : Ω ↦
      1 - k_n n a.1 0 * k_n n 0 b.1 / (k_n n 0 0 * k_n n a.1 b.1)) ?_ ?_
  · intro n
    exact (hcnp_n n).posSemidef_at (hpsd_n n) ⟨0, Metric.mem_ball_self zero_lt_one⟩
  · rintro ⟨z, hz⟩ ⟨w, hw⟩
    have h00 : (0 : ℂ) ∈ Ω := Metric.mem_ball_self zero_lt_one
    have hden : k 0 0 * k z w ≠ 0 :=
      mul_ne_zero (hne_lim ⟨0, h00⟩ ⟨0, h00⟩) (hne_lim ⟨z, hz⟩ ⟨w, hw⟩)
    refine tendsto_const_nhds.sub ?_
    refine ((htend z hz 0 h00).mul (htend 0 h00 w hw)).div
      ((htend 0 h00 0 h00).mul (htend z hz w hw)) hden

/-- **Limit closure of complete Nevanlinna--Pick kernels on the unit disc**: a pointwise limit of
holomorphic, positive semidefinite, complete Nevanlinna--Pick kernels `k_n` on `Metric.ball 0 1`
satisfying `k_n n z 0 = 1` and the Hardy--Szegő diagonal bound `‖k_n n w w‖ ≤ (1 - ‖w‖ ^ 2)⁻¹`
is a complete Nevanlinna--Pick kernel on `Metric.ball 0 1`. -/
theorem isCompleteNPKernel_of_tendsto_disc
    {k_n : ℕ → ℂ → ℂ → ℂ} {k : ℂ → ℂ → ℂ}
    (hhol : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun z ↦ k_n n z w) (Metric.ball (0 : ℂ) 1))
    (hpsd_n : ∀ n : ℕ,
      (scalarKernelMatrix (fun z w : Metric.ball (0 : ℂ) 1 ↦ k_n n z.1 w.1)).PosSemidef)
    (hnorm_n : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, k_n n z 0 = 1)
    (hdiag : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖k_n n w w‖ ≤ (1 - ‖w‖ ^ 2)⁻¹)
    (hcnp_n : ∀ n : ℕ, IsCompleteNPKernel (fun z w : Metric.ball (0 : ℂ) 1 ↦ k_n n z.1 w.1))
    (htend : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ k_n n z w) atTop (𝓝 (k z w))) :
    IsCompleteNPKernel (fun z w : Metric.ball (0 : ℂ) 1 ↦ k z.1 w.1) := by
  refine isCompleteNPKernel_of_tendsto_disc_of_locallyBounded hhol hpsd_n hnorm_n ?_ hcnp_n htend
  intro K hKΩ hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ h ↦ False.elim h⟩
  · obtain ⟨w₀, hw₀K, hw₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hKΩ hw₀K)
    have hden_pos : 0 < 1 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
    refine ⟨(1 - ‖w₀‖ ^ 2)⁻¹, fun n z hzK ↦ (hdiag n z (hKΩ hzK)).trans ?_⟩
    have hnorm_le : ‖z‖ ≤ ‖w₀‖ := hw₀max hzK
    have hsub_le : 1 - ‖w₀‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
      have : ‖z‖ ^ 2 ≤ ‖w₀‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg z, norm_nonneg w₀]) hnorm_le
      linarith
    exact inv_anti₀ hden_pos hsub_le

/-- Under the hypotheses of `isCompleteNPKernel_of_tendsto_disc`, the limit kernel `k` is in fact
a normalized complete Nevanlinna--Pick kernel at `0`. -/
theorem isNormalizedCompleteNPKernel_of_tendsto_disc
    {k_n : ℕ → ℂ → ℂ → ℂ} {k : ℂ → ℂ → ℂ}
    (hhol : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun z ↦ k_n n z w) (Metric.ball (0 : ℂ) 1))
    (hpsd_n : ∀ n : ℕ,
      (scalarKernelMatrix (fun z w : Metric.ball (0 : ℂ) 1 ↦ k_n n z.1 w.1)).PosSemidef)
    (hnorm_n : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1, k_n n z 0 = 1)
    (hdiag : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖k_n n w w‖ ≤ (1 - ‖w‖ ^ 2)⁻¹)
    (hcnp_n : ∀ n : ℕ, IsCompleteNPKernel (fun z w : Metric.ball (0 : ℂ) 1 ↦ k_n n z.1 w.1))
    (htend : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ k_n n z w) atTop (𝓝 (k z w))) :
    IsNormalizedCompleteNPKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩
      (fun z w : Metric.ball (0 : ℂ) 1 ↦ k z.1 w.1) := by
  have hcnp := isCompleteNPKernel_of_tendsto_disc hhol hpsd_n hnorm_n hdiag hcnp_n htend
  have hpsd := posSemidef_scalarKernelMatrix_of_tendsto hpsd_n fun z w ↦ htend z.1 z.2 w.1 w.2
  have hr : ∀ z : Metric.ball (0 : ℂ) 1, k z.1 0 = 1 := fun z ↦
    tendsto_nhds_unique (htend z.1 z.2 0 (Metric.mem_ball_self zero_lt_one))
      (tendsto_const_nhds.congr fun n ↦ (hnorm_n n z.1 z.2).symm)
  have hl : ∀ w : Metric.ball (0 : ℂ) 1, k 0 w.1 = 1 := fun w ↦ by
    have hH := ((posSemidef_scalarKernelMatrix_iff _).mp hpsd).isHermitian.apply
      w ⟨0, Metric.mem_ball_self zero_lt_one⟩
    simp only [Matrix.of_apply] at hH
    rw [hr w] at hH
    simpa using congrArg star hH
  exact (isCompleteNPKernel_iff_isNormalizedCompleteNPKernel hpsd hl hr).mp hcnp

end LimitsAndSums

/-! ### Holomorphic RKHS countable orthonormal basis factorization -/

section HolomorphicFactorization

private lemma continuous_of_differentiableOn_of_posSemidef
    {F : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ}
    (hpsd : (scalarKernelMatrix F).PosSemidef)
    (hhol : ∀ w : Metric.ball (0 : ℂ) 1, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      ∀ z : Metric.ball (0 : ℂ) 1, g z.1 = F z w)
    (hbdd : ∀ r < (1 : ℝ), ∃ C : ℝ, ∀ z : Metric.ball (0 : ℂ) 1, ‖z.1‖ ≤ r → ‖F z z‖ ≤ C) :
    Continuous (fun p : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 ↦ F p.1 p.2) := by
  have : Fact (scalarKernelMatrix F).PosSemidef := ⟨hpsd⟩
  let HF := _root_.RKHS.OfKernel (scalarKernelMatrix F)
  have hker_norm : ∀ a b : Metric.ball (0 : ℂ) 1, ‖_root_.RKHS.kernel HF a b‖ = ‖F a b‖ :=
    fun a b ↦ by
      simp [HF, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply, norm_smul]
  have hcont_kerFun : Continuous (_root_.RKHS.kerFun HF) := by
    rw [continuous_iff_continuousAt]
    rintro z₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    let δ : ℝ := (1 - ‖z₀.1‖) / 3
    have hz₀_lt : ‖z₀.1‖ < 1 := mem_ball_zero_iff.mp z₀.2
    have hδ_pos : 0 < δ := by positivity
    let r : ℝ := ‖z₀.1‖ + 2 * δ
    have hr_lt : r < 1 := by simp only [r, δ]; linarith
    obtain ⟨C, hC⟩ := hbdd r hr_lt
    let C' : ℝ := max C 0
    have hC'_nn : 0 ≤ C' := le_max_right C 0
    have hC' : ∀ z : Metric.ball (0 : ℂ) 1, ‖z.1‖ ≤ r → ‖F z z‖ ≤ C' :=
      fun z hz ↦ (hC z hz).trans (le_max_left C 0)
    have hball_sub : Metric.closedBall z₀.1 (2 * δ) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_eq_norm] at hζ
      rw [mem_ball_zero_iff]
      calc ‖ζ‖ = ‖(ζ - z₀.1) + z₀.1‖ := by ring_nf
        _ ≤ ‖ζ - z₀.1‖ + ‖z₀.1‖ := norm_add_le _ _
        _ ≤ 2 * δ + ‖z₀.1‖ := by linarith
        _ = r := by ring
        _ < 1 := hr_lt
    have hcs : ∀ a b : Metric.ball (0 : ℂ) 1, ‖F a b‖ ^ 2 ≤ ‖F a a‖ * ‖F b b‖ := fun a b ↦ by
      simpa only [hker_norm] using _root_.RKHS.norm_kernel_sq_le HF a b
    have h_ev_lip : ∀ᶠ z in 𝓝 z₀, ‖F z z - F z₀ z‖ ≤ (C' / δ) * ‖z.1 - z₀.1‖ := by
      have hmem : {z : Metric.ball (0 : ℂ) 1 | z.1 ∈ Metric.ball z₀.1 δ} ∈ 𝓝 z₀ :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds z₀.1 hδ_pos)
      filter_upwards [hmem] with z hz
      change z.1 ∈ Metric.ball z₀.1 δ at hz
      obtain ⟨fw, hfw_diff, hfw_eq⟩ := hhol z
      have hderiv_le : ∀ t ∈ Metric.ball z₀.1 δ, ‖deriv fw t‖ ≤ C' / δ := by
        intro t ht
        have hct_sub : Metric.closedBall t δ ⊆ Metric.ball (0 : ℂ) 1 := by
          intro ζ hζ
          refine hball_sub ?_
          rw [Metric.mem_closedBall, dist_eq_norm] at hζ ⊢
          rw [Metric.mem_ball, dist_eq_norm] at ht
          calc ‖ζ - z₀.1‖ = ‖(ζ - t) + (t - z₀.1)‖ := by ring_nf
            _ ≤ ‖ζ - t‖ + ‖t - z₀.1‖ := norm_add_le _ _
            _ ≤ δ + δ := by linarith
            _ = 2 * δ := by ring
        rw [← Complex.cderiv_eq_deriv Metric.isOpen_ball hfw_diff hδ_pos hct_sub]
        refine Complex.norm_cderiv_le hδ_pos fun ζ hζ ↦ ?_
        have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) 1 := hct_sub (Metric.sphere_subset_closedBall hζ)
        have hζ_norm : ‖ζ‖ ≤ r := by
          rw [Metric.mem_sphere, dist_eq_norm] at hζ
          rw [Metric.mem_ball, dist_eq_norm] at ht
          calc ‖ζ‖ = ‖(ζ - t) + (t - z₀.1) + z₀.1‖ := by ring_nf
            _ ≤ ‖(ζ - t) + (t - z₀.1)‖ + ‖z₀.1‖ := norm_add_le _ _
            _ ≤ ‖ζ - t‖ + ‖t - z₀.1‖ + ‖z₀.1‖ := by linarith [norm_add_le (ζ - t) (t - z₀.1)]
            _ ≤ δ + δ + ‖z₀.1‖ := by linarith
            _ = r := by simp only [r]; ring
        have hw_norm : ‖z.1‖ ≤ r := by
          rw [Metric.mem_ball, dist_eq_norm] at hz
          calc ‖z.1‖ = ‖(z.1 - z₀.1) + z₀.1‖ := by ring_nf
            _ ≤ ‖z.1 - z₀.1‖ + ‖z₀.1‖ := norm_add_le _ _
            _ ≤ r := by simp only [r]; linarith
        have hsq : ‖F ⟨ζ, hζ_mem⟩ z‖ ^ 2 ≤ C' ^ 2 := by
          calc ‖F ⟨ζ, hζ_mem⟩ z‖ ^ 2 ≤ ‖F ⟨ζ, hζ_mem⟩ ⟨ζ, hζ_mem⟩‖ * ‖F z z‖ :=
                hcs ⟨ζ, hζ_mem⟩ z
            _ ≤ C' * C' := mul_le_mul (hC' ⟨ζ, hζ_mem⟩ hζ_norm) (hC' z hw_norm)
                (norm_nonneg _) hC'_nn
            _ = C' ^ 2 := (sq C').symm
        have hle_C' : ‖F ⟨ζ, hζ_mem⟩ z‖ ≤ C' :=
          (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hC'_nn)
        rwa [hfw_eq ⟨ζ, hζ_mem⟩]
      have hdiff_ball : ∀ t ∈ Metric.ball z₀.1 δ, DifferentiableAt ℂ fw t := fun t ht ↦
        hfw_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
          (hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) ht))))
      have hmv := (convex_ball z₀.1 δ).norm_image_sub_le_of_norm_deriv_le hdiff_ball hderiv_le
        (Metric.mem_ball_self hδ_pos) hz
      rwa [hfw_eq z, hfw_eq z₀] at hmv
    have h_diff_z₀ : ContinuousAt (fun z : Metric.ball (0 : ℂ) 1 ↦ F z z₀) z₀ := by
      obtain ⟨f0, hf0_diff, hf0_eq⟩ := hhol z₀
      have hf0 : ContinuousAt f0 z₀.1 :=
        hf0_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds z₀.2)
      have heq : (fun z : Metric.ball (0 : ℂ) 1 ↦ F z z₀) = f0 ∘ Subtype.val := by
        ext z
        exact (hf0_eq z).symm
      rw [heq]
      exact hf0.comp continuous_subtype_val.continuousAt
    have htend1 : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖F z z - F z₀ z‖) (𝓝 z₀) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev_lip
      have hsub : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ (C' / δ) * ‖z.1 - z₀.1‖)
          (𝓝 z₀) (𝓝 ((C' / δ) * ‖z₀.1 - z₀.1‖)) :=
        ((continuous_subtype_val.sub continuous_const).norm.const_mul (C' / δ)).continuousAt
      simpa using hsub
    have htend2 : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖F z z₀ - F z₀ z₀‖) (𝓝 z₀) (𝓝 0) := by
      have h := (h_diff_z₀.tendsto.sub (tendsto_const_nhds (x := F z₀ z₀))).norm
      simpa using h
    have h_bound : ∀ z : Metric.ball (0 : ℂ) 1,
        ‖_root_.RKHS.kerFun HF z - _root_.RKHS.kerFun HF z₀‖ ^ 2 ≤
          ‖F z z - F z₀ z‖ + ‖F z z₀ - F z₀ z₀‖ := fun z ↦ by
      rw [_root_.RKHS.norm_kerFun_sub_kerFun_sq]
      have h_op : ‖_root_.RKHS.kernel HF z z - _root_.RKHS.kernel HF z₀ z -
          _root_.RKHS.kernel HF z z₀ + _root_.RKHS.kernel HF z₀ z₀‖ =
          ‖F z z - F z₀ z - F z z₀ + F z₀ z₀‖ := by
        have hsum : _root_.RKHS.kernel HF z z - _root_.RKHS.kernel HF z₀ z -
            _root_.RKHS.kernel HF z z₀ + _root_.RKHS.kernel HF z₀ z₀ =
            (F z z - F z₀ z - F z z₀ + F z₀ z₀) • ContinuousLinearMap.id ℂ ℂ := by
          ext
          simp [HF, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]
        rw [hsum, norm_smul, ContinuousLinearMap.norm_id, mul_one]
      rw [h_op]
      have hrew : F z z - F z₀ z - F z z₀ + F z₀ z₀ = (F z z - F z₀ z) - (F z z₀ - F z₀ z₀) := by
        ring
      rw [hrew]
      exact norm_sub_le _ _
    have hsq_tend : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦
        ‖_root_.RKHS.kerFun HF z - _root_.RKHS.kerFun HF z₀‖ ^ 2) (𝓝 z₀) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ sq_nonneg _) h_bound
      simpa using htend1.add htend2
    have hnorm_tend : Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦
        ‖_root_.RKHS.kerFun HF z - _root_.RKHS.kerFun HF z₀‖) (𝓝 z₀) (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
    simpa [sub_zero] using hnorm_tend
  have hcont_op : Continuous (fun p : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 ↦
      _root_.RKHS.kernel HF p.1 p.2) :=
    (_root_.RKHS.continuous_kernel_iff_continuous_kerFun HF).mpr hcont_kerFun
  have h_eval : (fun p : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 ↦ F p.1 p.2) =
      fun p ↦ _root_.RKHS.kernel HF p.1 p.2 1 := by
    ext p
    simp [HF, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]
  rw [h_eval]
  exact hcont_op.clm_apply continuous_const

private lemma separableSpace_of_continuous_kerFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [_root_.RKHS ℂ H X ℂ]
    (hcont : Continuous (_root_.RKHS.kerFun H)) :
    TopologicalSpace.SeparableSpace H := by
  let S : Set H := Set.range (fun x : X ↦ _root_.RKHS.kerFun H x 1)
  have hcont1 : Continuous (fun x : X ↦ _root_.RKHS.kerFun H x 1) :=
    hcont.clm_apply continuous_const
  have hS_sep : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.isSeparable_range hcont1
  have hspan_sep : TopologicalSpace.IsSeparable ((Submodule.span ℂ S).topologicalClosure : Set H) :=
    hS_sep.span.closure
  have htop : (Submodule.span ℂ S).topologicalClosure = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← _root_.RKHS.kerFun_dense (𝕜 := ℂ) (H := H) (X := X) (V := ℂ)]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, v, rfl⟩
    have hsmul : _root_.RKHS.kerFun H x v = v • _root_.RKHS.kerFun H x 1 := by
      simpa using (_root_.RKHS.kerFun H x).map_smul v (1 : ℂ)
    rw [hsmul]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
  rw [htop] at hspan_sep
  exact TopologicalSpace.isSeparable_univ_iff.mp hspan_sep

private lemma countable_of_orthonormal_of_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] {w : Set H}
    (hw : Orthonormal ℂ ((↑) : w → H)) : Countable w := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hD_cnt
  have hdist : ∀ x y : w, x ≠ y → Real.sqrt 2 ≤ dist (x : H) (y : H) := fun x y hxy ↦ by
    have hsq : ‖(x : H) - (y : H)‖ ^ 2 = 2 := by
      have hx : ⟪(x : H), (x : H)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hw.1 x]
        norm_num
      have hy : ⟪(y : H), (y : H)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hw.1 y]
        norm_num
      have hxy0 : ⟪(x : H), (y : H)⟫_ℂ = 0 := hw.2 hxy
      have hyx0 : ⟪(y : H), (x : H)⟫_ℂ = 0 := hw.2 hxy.symm
      have h_inner : ⟪(x : H) - (y : H), (x : H) - (y : H)⟫_ℂ = 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hx, hy, hxy0, hyx0]
        norm_num
      rw [inner_self_eq_norm_sq_to_K] at h_inner
      have h_eq : ((‖(x : H) - (y : H)‖ ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
        simpa using h_inner
      exact Complex.ofReal_injective h_eq
    rw [dist_eq_norm]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq.ge⟩
  have hmem : ∀ x : w, ∃ d : D, (d : H) ∈ Metric.ball (x : H) (1 / 2) := fun x ↦ by
    obtain ⟨d, hd_ball, hdD⟩ :=
      Metric.dense_iff.mp hD_dense (x : H) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, hd_ball⟩
  choose φ hφ using hmem
  refine Function.Injective.countable (f := φ) fun x y hxy ↦ ?_
  by_contra hne
  have h1 : dist (x : H) (φ x : H) < 1 / 2 := by
    simpa [dist_comm] using Metric.mem_ball.mp (hφ x)
  have h2 : dist (y : H) (φ y : H) < 1 / 2 := by
    simpa [dist_comm] using Metric.mem_ball.mp (hφ y)
  have htri : dist (x : H) (y : H) < 1 := by
    calc dist (x : H) (y : H) ≤ dist (x : H) (φ x : H) + dist (φ x : H) (y : H) :=
          dist_triangle _ _ _
      _ = dist (x : H) (φ x : H) + dist (y : H) (φ y : H) := by
          rw [hxy, dist_comm (φ y : H) (y : H)]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hge := hdist x y hne
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma differentiableOn_of_mem_ofKernel
    {F : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ}
    (hpsd : (scalarKernelMatrix F).PosSemidef)
    (hhol : ∀ w : Metric.ball (0 : ℂ) 1, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      ∀ z : Metric.ball (0 : ℂ) 1, g z.1 = F z w)
    (hcont : Continuous (fun p : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 ↦ F p.1 p.2)) :
    ∀ f : let _ : Fact (scalarKernelMatrix F).PosSemidef := ⟨hpsd⟩;
        _root_.RKHS.OfKernel (scalarKernelMatrix F),
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
        ∀ z : Metric.ball (0 : ℂ) 1, g z.1 = f z := by
  classical
  have : Fact (scalarKernelMatrix F).PosSemidef := ⟨hpsd⟩
  let HF := _root_.RKHS.OfKernel (scalarKernelMatrix F)
  intro f
  let extf : HF → ℂ → ℂ := fun h z ↦ if hz : z ∈ Metric.ball (0 : ℂ) 1 then h ⟨z, hz⟩ else 0
  refine ⟨extf f, ?_, fun z ↦ ?_⟩
  · let T : Set HF := Set.range (fun w : Metric.ball (0 : ℂ) 1 ↦ _root_.RKHS.kerFun HF w 1)
    have hspan_diff : ∀ g ∈ Submodule.span ℂ T,
        DifferentiableOn ℂ (extf g) (Metric.ball (0 : ℂ) 1) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, rfl⟩ := hx
        obtain ⟨gw, hgw_diff, hgw_eq⟩ := hhol w
        refine hgw_diff.congr fun z hz ↦ ?_
        have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := hz
        dsimp only [extf]
        split_ifs
        rw [hgw_eq ⟨z, hz⟩]
        simp [HF, _root_.RKHS.kerFun_apply, _root_.RKHS.OfKernel.kernel_ofKernel,
          scalarKernelMatrix_apply]
      | zero =>
        have heq : extf 0 = fun _ ↦ (0 : ℂ) := by
          ext z
          dsimp only [extf]
          split_ifs <;> simp [_root_.RKHS.coe_zero]
        rw [heq]
        exact differentiableOn_const (0 : ℂ)
      | add x y _ _ hx hy =>
        have heq : extf (x + y) = extf x + extf y := by
          ext z
          dsimp only [extf, Pi.add_apply]
          split_ifs <;> simp [_root_.RKHS.coe_add]
        rw [heq]
        exact hx.add hy
      | smul c x _ hx =>
        have heq : extf (c • x) = fun z ↦ c * extf x z := by
          ext z
          dsimp only [extf]
          split_ifs <;> simp [_root_.RKHS.coe_smul]
        rw [heq]
        exact hx.const_smul c
    have htop : (Submodule.span ℂ T).topologicalClosure = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← _root_.RKHS.kerFun_dense (𝕜 := ℂ) (H := HF) (X := Metric.ball (0 : ℂ) 1) (V := ℂ)]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨w, v, rfl⟩
      have hsmul : _root_.RKHS.kerFun HF w v = v • _root_.RKHS.kerFun HF w 1 := by
        simpa using (_root_.RKHS.kerFun HF w).map_smul v (1 : ℂ)
      rw [hsmul]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨w, rfl⟩)
    have hf_mem : f ∈ closure (Submodule.span ℂ T : Set HF) := by
      change f ∈ (Submodule.span ℂ T).topologicalClosure
      rw [htop]
      trivial
    obtain ⟨g, hg_mem, hg_tend⟩ := mem_closure_iff_seq_limit.mp hf_mem
    have hcont_kerFun : Continuous (_root_.RKHS.kerFun HF) := by
      rw [← _root_.RKHS.continuous_kernel_iff_continuous_kerFun]
      have h_eq : (fun p : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 ↦
          _root_.RKHS.kernel HF p.1 p.2) =
          fun p ↦ (F p.1 p.2) • ContinuousLinearMap.id ℂ ℂ := by
        ext p
        simp [HF, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]
      rw [h_eq]
      exact hcont.smul continuous_const
    have hlu : TendstoLocallyUniformlyOn
        (fun n z ↦ extf (g n) z) (extf f) atTop (Metric.ball (0 : ℂ) 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
      intro K hKΩ hK
      have hK' : IsCompact (Subtype.val ⁻¹' K : Set (Metric.ball (0 : ℂ) 1)) :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe])
      let K' : Set (Metric.ball (0 : ℂ) 1) := Subtype.val ⁻¹' K
      obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ K', ‖_root_.RKHS.kerFun HF x‖ ≤ C := by
        rcases K'.eq_empty_or_nonempty with hKe | hKne
        · exact ⟨0, fun x hx ↦ False.elim (by rw [hKe] at hx; exact hx)⟩
        · obtain ⟨x₀, _, hx₀max⟩ :=
            hK'.exists_isMaxOn hKne hcont_kerFun.norm.continuousOn
          exact ⟨‖_root_.RKHS.kerFun HF x₀‖, fun x hx ↦ hx₀max hx⟩
      have hunif := _root_.RKHS.tendstoUniformlyOn_of_norm_kerFun_le hC hg_tend
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      filter_upwards [hunif ε hε] with n hn z hzK
      have hzΩ : z ∈ Metric.ball (0 : ℂ) 1 := hKΩ hzK
      have hdist := hn ⟨z, hzΩ⟩ hzK
      dsimp only [extf]
      split_ifs
      exact hdist
    exact hlu.differentiableOn (Eventually.of_forall fun n ↦ hspan_diff (g n) (hg_mem n))
      Metric.isOpen_ball
  · have hz_mem : z.1 ∈ Metric.ball (0 : ℂ) 1 := z.2
    dsimp only [extf]
    split_ifs
    rfl

/-- **Countable holomorphic orthonormal-basis factorization of positive semidefinite kernels on
the unit disc**: if `F` is a positive semidefinite kernel on `Metric.ball (0 : ℂ) 1` whose
first-argument slices extend holomorphically to `Metric.ball (0 : ℂ) 1` and whose diagonal is
bounded on concentric subdiscs `‖z‖ ≤ r < 1`, then there exists a sequence `c : ℕ → ℂ → ℂ` of
holomorphic functions on `Metric.ball (0 : ℂ) 1` such that
`HasSum (fun ν ↦ c ν z.1 * star (c ν w.1)) (F z w)` for all `z, w ∈ Metric.ball (0 : ℂ) 1`,
and if `F 0 0 = 0` then `c ν 0 = 0` for all `ν`. -/
theorem exists_countable_holomorphic_basis_of_posSemidef
    {F : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 → ℂ}
    (hpsd : (scalarKernelMatrix F).PosSemidef)
    (hhol : ∀ w : Metric.ball (0 : ℂ) 1, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      ∀ z : Metric.ball (0 : ℂ) 1, g z.1 = F z w)
    (hbdd : ∀ r < (1 : ℝ), ∃ C : ℝ, ∀ z : Metric.ball (0 : ℂ) 1, ‖z.1‖ ≤ r → ‖F z z‖ ≤ C) :
    ∃ c : ℕ → ℂ → ℂ,
      (∀ ν : ℕ, DifferentiableOn ℂ (c ν) (Metric.ball (0 : ℂ) 1)) ∧
      (∀ z w : Metric.ball (0 : ℂ) 1, HasSum (fun ν ↦ c ν z.1 * star (c ν w.1)) (F z w)) ∧
      (F ⟨0, Metric.mem_ball_self zero_lt_one⟩ ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 0 →
        ∀ ν : ℕ, c ν 0 = 0) := by
  classical
  have hcont := continuous_of_differentiableOn_of_posSemidef hpsd hhol hbdd
  have : Fact (scalarKernelMatrix F).PosSemidef := ⟨hpsd⟩
  let HF := _root_.RKHS.OfKernel (scalarKernelMatrix F)
  have hcont_kerFun : Continuous (_root_.RKHS.kerFun HF) := by
    rw [← _root_.RKHS.continuous_kernel_iff_continuous_kerFun]
    have h_eq : (fun p : Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1 ↦
        _root_.RKHS.kernel HF p.1 p.2) =
        fun p ↦ (F p.1 p.2) • ContinuousLinearMap.id ℂ ℂ := by
      ext p
      simp [HF, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply]
    rw [h_eq]
    exact hcont.smul continuous_const
  have : TopologicalSpace.SeparableSpace HF := separableSpace_of_continuous_kerFun hcont_kerFun
  obtain ⟨wset, b, hb_coe⟩ := exists_hilbertBasis ℂ HF
  have : Countable wset := countable_of_orthonormal_of_separable
    (by simpa only [hb_coe] using b.orthonormal)
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat wset
  let bnat : ℕ → HF := fun ν ↦ if h : ∃ x : wset, e x = ν then b h.choose else 0
  let c : ℕ → ℂ → ℂ := fun ν z ↦ if h : z ∈ Metric.ball (0 : ℂ) 1 then bnat ν ⟨z, h⟩ else 0
  have hhasSum : ∀ z w : Metric.ball (0 : ℂ) 1,
      HasSum (fun ν ↦ c ν z.1 * star (c ν w.1)) (F z w) := by
    intro z w
    have hb_sum : HasSum (fun x : wset ↦ b x z * star (b x w)) (F z w) := by
      have h := hasSum_hilbertBasis_mul_star_kernel b z w
      simpa [HF, _root_.RKHS.OfKernel.kernel_ofKernel, scalarKernelMatrix_apply] using h
    rw [← he_inj.hasSum_iff (f := fun ν ↦ c ν z.1 * star (c ν w.1))]
    · refine hb_sum.congr_fun fun x ↦ ?_
      have hex : ∃ y : wset, e y = e x := ⟨x, rfl⟩
      have hchoose : hex.choose = x := he_inj hex.choose_spec
      have hz_mem : z.1 ∈ Metric.ball (0 : ℂ) 1 := z.2
      have hw_mem : w.1 ∈ Metric.ball (0 : ℂ) 1 := w.2
      change c (e x) z.1 * star (c (e x) w.1) = b x z * star (b x w)
      have hcz : c (e x) z.1 = b x z := by
        dsimp only [c, bnat]
        split_ifs
        rw [hchoose]
      have hcw : c (e x) w.1 = b x w := by
        dsimp only [c, bnat]
        split_ifs
        rw [hchoose]
      rw [hcz, hcw]
    · intro ν hν
      have hnot : ¬ ∃ x : wset, e x = ν := by
        rintro ⟨x, rfl⟩
        exact hν (Set.mem_range_self x)
      have hz_mem : z.1 ∈ Metric.ball (0 : ℂ) 1 := z.2
      have hbnat : bnat ν = 0 := by
        dsimp only [bnat]
        split_ifs
        rfl
      have hcz : c ν z.1 = 0 := by
        dsimp only [c]
        split_ifs
        simp [hbnat]
      rw [hcz, zero_mul]
  refine ⟨c, ?_, hhasSum, ?_⟩
  · intro ν
    obtain ⟨gν, hgν_diff, hgν_eq⟩ := differentiableOn_of_mem_ofKernel hpsd hhol hcont (bnat ν)
    refine hgν_diff.congr fun z hz ↦ ?_
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := hz
    dsimp only [c]
    split_ifs
    exact (hgν_eq ⟨z, hz⟩).symm
  · intro hF0 ν
    have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
    have hsum0 := Complex.reCLM.hasSum (hhasSum ⟨0, h00⟩ ⟨0, h00⟩)
    rw [hF0, map_zero] at hsum0
    have hterm : ∀ k : ℕ, (Complex.reCLM (c k 0 * star (c k 0))) = ‖c k 0‖ ^ 2 := fun k ↦ by
      change (c k 0 * star (c k 0)).re = ‖c k 0‖ ^ 2
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hsum0
    have hle := le_hasSum hsum0 ν fun k _ ↦ sq_nonneg (‖c k 0‖)
    have hsq0 : ‖c ν 0‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end HolomorphicFactorization

end PaperLib.RKHS
