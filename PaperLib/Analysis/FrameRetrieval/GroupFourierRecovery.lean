module

public import PaperLib.Analysis.FrameRetrieval.GroupFrame
public import PaperLib.RepresentationTheory.Character.GroupFourier

/-!
# General Finite-Group Fourier Matrix Recovery

Operator-valued group Fourier recovery for unitary representations decomposed into left
multiplication blocks over pairwise inequivalent irreducible representations of a finite group:
the exact block recovery identity `B̂_i * Â_iᴴ = |G|⁻¹ * d_i • M_{F̂(ρ_i)}` (with `F(g) =
⟪ϱ(g) A, B⟫_ℂ`), the right-multiplication injectivity criterion for injectivity of the analysis map
and cyclicity, and the Fourier inversion reconstruction identity.

## Main declarations

- `Representation.block_mul_conjTranspose_eq_fourierTransform`
- `Representation.injective_analysisMap_groupFrame_iff_forall_injective_mul_conjTranspose`
- `Representation.isCyclicVector_iff_forall_injective_mul_conjTranspose`
- `Representation.analysisMap_groupFrame_eq_sum_trace_fourierTransform`
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Representation

section GroupFourierRecovery

open InnerProductSpace
open scoped Matrix.Norms.Frobenius

private lemma inner_eq_sum_piLp_matrix {H ι : Type*} {κ : ι → Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [∀ i, Fintype (κ i)]
    (𝒦 : ∀ i : ι, Submodule ℂ (Matrix (κ i) (κ i) ℂ))
    (S : H ≃ₗᵢ[ℂ] PiLp 2 fun i : ι ↦ 𝒦 i) (u v : H) :
    ⟪u, v⟫_ℂ = ∑ i : ι, ⟪((S u i : 𝒦 i) : Matrix (κ i) (κ i) ℂ),
      ((S v i : 𝒦 i) : Matrix (κ i) (κ i) ℂ)⟫_ℂ := by
  have hnorm_sq (x : H) :
      ((‖x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : ι, ∑ a : κ i, ∑ b : κ i, ((Complex.normSq ((S x i : 𝒦 i).1 a b) : ℝ) : ℂ) := by
    rw [← S.norm_map x, PiLp.norm_sq_eq_of_L2]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfr := congrArg ((↑) : ℝ → ℂ)
      (Matrix.frobenius_norm_sq_eq_sum_normSq ((S x i : 𝒦 i) : Matrix (κ i) (κ i) ℂ))
    simpa using hfr
  have h1 (z : H) : ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := by
    simp [Complex.ofReal_pow]
  have he_H (a b : H) : ((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ) =
      2 * (⟪a, b⟫_ℂ + ⟪b, a⟫_ℂ) := by
    rw [h1 (a + b), h1 (a - b), inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hpol_H :
      (4 : ℂ) * ⟪u, v⟫_ℂ =
        ((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * (((‖u + Complex.I • v‖ ^ 2 : ℝ) : ℂ) -
            ((‖u - Complex.I • v‖ ^ 2 : ℝ) : ℂ)) := by
    rw [he_H u v, he_H u (Complex.I • v), inner_smul_right, inner_smul_left]
    simp only [Complex.conj_I]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [hI]; ring
  have hpol_C (z w : ℂ) :
      ((Complex.normSq (z + w) : ℝ) : ℂ) - ((Complex.normSq (z - w) : ℝ) : ℂ) -
        Complex.I * (((Complex.normSq (z + Complex.I * w) : ℝ) : ℂ) -
          ((Complex.normSq (z - Complex.I * w) : ℝ) : ℂ)) =
        4 * (star z * w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, RCLike.star_def]
    apply Complex.ext <;> simp <;> ring
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [hpol_H, hnorm_sq (u + v), hnorm_sq (u - v), hnorm_sq (u + Complex.I • v),
    hnorm_sq (u - Complex.I • v)]
  simp only [S.map_add, S.map_sub, S.map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.frobenius_inner_eq_sum_conj_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ hpol_C _ _

/-- **Fourier block recovery formula**: under an equivariant unitary equivalence `S` decomposing `ϱ`
into left-multiplication blocks `𝒦 i ≤ Matrix (κ i) (κ i) ℂ`, the Fourier transform of
`F g = ⟪ϱ g A, B⟫_ℂ` at an irreducible block `ρ i` recovers `B̂ i * (Â i)ᴴ` up to `|G|⁻¹ * d_i`. -/
theorem block_mul_conjTranspose_eq_fourierTransform {G H ι : Type*} {κ : ι → Type*}
    [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : ∀ i : ι, Representation ℂ G (EuclideanSpace ℂ (κ i))) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (ϱ : Representation ℂ G H) (𝒦 : ∀ i : ι, Submodule ℂ (Matrix (κ i) (κ i) ℂ))
    (S : H ≃ₗᵢ[ℂ] PiLp 2 fun i : ι ↦ 𝒦 i)
    (heq : ∀ (g : G) (B : H) (i : ι), ((S (ϱ g B) i : 𝒦 i) : Matrix (κ i) (κ i) ℂ) =
      Matrix.toEuclideanLin.symm (ρ i g) * ((S B i : 𝒦 i) : Matrix (κ i) (κ i) ℂ))
    (A B : H) (i : ι) :
    ((S B i : 𝒦 i) : Matrix (κ i) (κ i) ℂ) * ((S A i : 𝒦 i) : Matrix (κ i) (κ i) ℂ)ᴴ =
      ((Fintype.card G : ℂ)⁻¹ * (Fintype.card (κ i) : ℂ)) •
        Matrix.toEuclideanLin.symm
          (TauCeti.fourierTransform (fun g ↦ ⟪ϱ g A, B⟫_ℂ) (ρ i)) := by
  classical
  let Ahat : ∀ j : ι, Matrix (κ j) (κ j) ℂ := fun j ↦ (S A j : 𝒦 j)
  let Bhat : ∀ j : ι, Matrix (κ j) (κ j) ℂ := fun j ↦ (S B j : 𝒦 j)
  let M : ∀ j : ι, G → Matrix (κ j) (κ j) ℂ := fun j g ↦ Matrix.toEuclideanLin.symm (ρ j g)
  have hF (g : G) :
      ⟪ϱ g A, B⟫_ℂ = ∑ j : ι, ∑ c : κ j, ∑ d : κ j,
        (Bhat j * (Ahat j)ᴴ) c d * star (M j g c d) := by
    rw [inner_eq_sum_piLp_matrix 𝒦 S (ϱ g A) B]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪((S (ϱ g A) j : 𝒦 j) : Matrix (κ j) (κ j) ℂ), Bhat j⟫_ℂ = _
    rw [heq g A j]
    change ⟪M j g * Ahat j, Bhat j⟫_ℂ = _
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def]
  have hFT : Matrix.toEuclideanLin.symm
        (TauCeti.fourierTransform (fun g ↦ ⟪ϱ g A, B⟫_ℂ) (ρ i)) =
      ((Fintype.card G : ℂ) * (Fintype.card (κ i) : ℂ)⁻¹) • (Bhat i * (Ahat i)ᴴ) := by
    ext a b
    rw [TauCeti.fourierTransform_def, map_sum]
    simp_rw [map_smul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M, hF]
    have hschur : ∀ (j : ι) (c d : κ j),
        ∑ g : G, (Bhat j * (Ahat j)ᴴ) c d * star (M j g c d) * M i g a b =
          (Bhat j * (Ahat j)ᴴ) c d * ((Fintype.card G : ℂ) *
            if h : i = j then
              if h ▸ a = c ∧ h ▸ b = d then (Fintype.card (κ i) : ℂ)⁻¹ else 0
            else 0) := by
      intro j c d
      have hs := TauCeti.schur_orthogonality_matrix_entry_unitary ρ hind hunit
        (fun l ↦ EuclideanSpace.basisFun (κ l) ℂ) a b c d
      have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [finrank_euclideanSpace] at hs
      have hsum : ∑ g : G, M i g a b * star (M j g c d) = (Fintype.card G : ℂ) *
          if h : i = j then
            if h ▸ a = c ∧ h ▸ b = d then (Fintype.card (κ i) : ℂ)⁻¹ else 0
          else 0 := by
        rw [← hs, ← mul_assoc, mul_inv_cancel₀ hGne, one_mul]; rfl
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    have hsum1 : ∑ g : G, (∑ j : ι, ∑ c : κ j, ∑ d : κ j,
          (Bhat j * (Ahat j)ᴴ) c d * star (M j g c d)) * M i g a b =
        ∑ j : ι, ∑ c : κ j, ∑ d : κ j,
          ∑ g : G, (Bhat j * (Ahat j)ᴴ) c d * star (M j g c d) * M i g a b := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    have hsum2 : ∑ g : G, (∑ j : ι, ∑ c : κ j, ∑ d : κ j,
          (Bhat j * (Ahat j)ᴴ) c d * star (M j g c d)) * M i g a b =
        ∑ j : ι, ∑ c : κ j, ∑ d : κ j, (Bhat j * (Ahat j)ᴴ) c d *
          ((Fintype.card G : ℂ) * if h : i = j then
            if h ▸ a = c ∧ h ▸ b = d then (Fintype.card (κ i) : ℂ)⁻¹ else 0 else 0) := by
      rw [hsum1]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ hschur j c d
    rw [hsum2, Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
    · rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ a) h)]
      · rw [Finset.sum_eq_single b _ (fun h ↦ absurd (Finset.mem_univ b) h)]
        · simp only [↓reduceDIte, and_self, ↓reduceIte]; exact mul_comm _ _
        · intro d _ hdb; simp [hdb.symm]
      · intro c _ hca; exact Finset.sum_eq_zero fun d _ ↦ by simp [hca.symm]
    · intro j _ hij
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hij]
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdne : (Fintype.card (κ i) : ℂ) ≠ 0 := by
    have hr := (inferInstance : (ρ i).IsIrreducible).natCast_finrank_ne_zero
    rwa [finrank_euclideanSpace] at hr
  rw [hFT, smul_smul]
  have hsc : ((Fintype.card G : ℂ)⁻¹ * (Fintype.card (κ i) : ℂ)) *
      ((Fintype.card G : ℂ) * (Fintype.card (κ i) : ℂ)⁻¹) = 1 := by field_simp [hGne, hdne]
  rw [hsc, one_smul]

/-- **Injectivity criterion for block-matrix Fourier recovery**: `V_A^ϱ` is injective iff right
multiplication by `(S A i)ᴴ` is injective on every isotypic block `𝒦 i`. -/
theorem injective_analysisMap_groupFrame_iff_forall_injective_mul_conjTranspose
    {G H ι : Type*} {κ : ι → Type*} [Group G] [Finite G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : ∀ i : ι, Representation ℂ G (EuclideanSpace ℂ (κ i))) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (ϱ : Representation ℂ G H) (𝒦 : ∀ i : ι, Submodule ℂ (Matrix (κ i) (κ i) ℂ))
    (S : H ≃ₗᵢ[ℂ] PiLp 2 fun i : ι ↦ 𝒦 i)
    (heq : ∀ (g : G) (B : H) (i : ι), ((S (ϱ g B) i : 𝒦 i) : Matrix (κ i) (κ i) ℂ) =
      Matrix.toEuclideanLin.symm (ρ i g) * ((S B i : 𝒦 i) : Matrix (κ i) (κ i) ℂ))
    (A : H) :
    Function.Injective (TauCeti.analysisMap ℂ (groupFrame ϱ A)) ↔
      ∀ i : ι, Function.Injective fun B : 𝒦 i ↦
        (B : Matrix (κ i) (κ i) ℂ) * ((S A i : 𝒦 i) : Matrix (κ i) (κ i) ℂ)ᴴ := by
  classical
  let _ := Fintype.ofFinite G
  have hlin_inj (i : ι) :
      (Function.Injective fun B : 𝒦 i ↦
        (B : Matrix (κ i) (κ i) ℂ) * ((S A i : 𝒦 i) : Matrix (κ i) (κ i) ℂ)ᴴ) ↔
        ∀ B : 𝒦 i,
          (B : Matrix (κ i) (κ i) ℂ) * ((S A i : 𝒦 i) : Matrix (κ i) (κ i) ℂ)ᴴ = 0 → B = 0 := by
    let L : 𝒦 i →ₗ[ℂ] Matrix (κ i) (κ i) ℂ :=
      { toFun := fun B ↦ (B : Matrix (κ i) (κ i) ℂ) * ((S A i : 𝒦 i) : Matrix (κ i) (κ i) ℂ)ᴴ
        map_add' := fun B₁ B₂ ↦ by simp [Matrix.add_mul]
        map_smul' := fun c B ↦ by simp }
    exact injective_iff_map_eq_zero L
  rw [injective_iff_map_eq_zero]
  simp_rw [hlin_inj]
  constructor
  · intro hV i B₀ hB₀
    let b_vec : PiLp 2 fun j : ι ↦ 𝒦 j := WithLp.toLp 2 fun j ↦
      if h : j = i then h ▸ B₀ else 0
    have hB : TauCeti.analysisMap ℂ (groupFrame ϱ A) (S.symm b_vec) = 0 := by
      refine PiLp.ext fun g ↦ ?_
      simp only [TauCeti.analysisMap_apply, groupFrame_apply, PiLp.zero_apply]
      rw [inner_eq_sum_piLp_matrix 𝒦 S (ϱ g A) (S.symm b_vec), S.apply_symm_apply,
        Finset.sum_eq_single i]
      · have hb : (b_vec i : Matrix (κ i) (κ i) ℂ) = B₀ := by simp [b_vec]
        change ⟪((S (ϱ g A) i : 𝒦 i) : Matrix (κ i) (κ i) ℂ),
          (b_vec i : Matrix (κ i) (κ i) ℂ)⟫_ℂ = 0
        rw [hb, heq g A i, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.trace_mul_cycle, hB₀, Matrix.zero_mul,
          Matrix.trace_zero]
      · intro j _ hji
        have hbj : (b_vec j : Matrix (κ j) (κ j) ℂ) = 0 := by simp [b_vec, hji]
        rw [hbj, inner_zero_right]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hb0 : b_vec = 0 := by simpa using congrArg S (hV (S.symm b_vec) hB)
    simpa [b_vec] using congrArg (· i) hb0
  · intro hall B hB
    apply S.injective; rw [map_zero]
    refine PiLp.ext fun i ↦ hall i (S B i) ?_
    rw [block_mul_conjTranspose_eq_fourierTransform ρ hind hunit ϱ 𝒦 S heq A B i]
    have hF0 : (fun g ↦ ⟪ϱ g A, B⟫_ℂ) = 0 := funext fun g ↦ by
      simpa [TauCeti.analysisMap_apply, groupFrame_apply] using congrArg (· g) hB
    rw [hF0, TauCeti.fourierTransform_zero, map_zero, smul_zero]

/-- Cyclicity of `A` for `ϱ` is equivalent to injectivity of right multiplication by `(S A i)ᴴ`
on every isotypic block `𝒦 i`. -/
theorem isCyclicVector_iff_forall_injective_mul_conjTranspose
    {G H ι : Type*} {κ : ι → Type*} [Group G] [Finite G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (ρ : ∀ i : ι, Representation ℂ G (EuclideanSpace ℂ (κ i))) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (ϱ : Representation ℂ G H) (𝒦 : ∀ i : ι, Submodule ℂ (Matrix (κ i) (κ i) ℂ))
    (S : H ≃ₗᵢ[ℂ] PiLp 2 fun i : ι ↦ 𝒦 i)
    (heq : ∀ (g : G) (B : H) (i : ι), ((S (ϱ g B) i : 𝒦 i) : Matrix (κ i) (κ i) ℂ) =
      Matrix.toEuclideanLin.symm (ρ i g) * ((S B i : 𝒦 i) : Matrix (κ i) (κ i) ℂ))
    (A : H) :
    IsCyclicVector ℂ ϱ A ↔
      ∀ i : ι, Function.Injective fun B : 𝒦 i ↦
        (B : Matrix (κ i) (κ i) ℂ) * ((S A i : 𝒦 i) : Matrix (κ i) (κ i) ℂ)ᴴ :=
  (isCyclicVector_iff_injective_analysisMap ϱ A).trans
    (injective_analysisMap_groupFrame_iff_forall_injective_mul_conjTranspose
      ρ hind hunit ϱ 𝒦 S heq A)

/-- Fourier inversion recovery of the analysis coefficient `⟪ϱ g A, B⟫_ℂ` from the block-matrix
Fourier transforms of a complete family of pairwise inequivalent irreducible representations. -/
theorem analysisMap_groupFrame_eq_sum_trace_fourierTransform
    {G H ι : Type*} {κ : ι → Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [∀ i, Fintype (κ i)]
    (ρ : ∀ i : ι, Representation ℂ G (EuclideanSpace ℂ (κ i))) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (ϱ : Representation ℂ G H) (A B : H) (g : G) :
    ⟪ϱ g A, B⟫_ℂ = (Fintype.card G : ℂ)⁻¹ *
      ∑ i : ι, (Fintype.card (κ i) : ℂ) *
        LinearMap.trace ℂ (EuclideanSpace ℂ (κ i))
          (ρ i g⁻¹ ∘ₗ TauCeti.fourierTransform (fun x ↦ ⟪ϱ x A, B⟫_ℂ) (ρ i)) := by
  have hinv := TauCeti.fourier_inversion ρ hind hcard (fun x ↦ ⟪ϱ x A, B⟫_ℂ) g
  simpa only [finrank_euclideanSpace] using hinv

end GroupFourierRecovery

end Representation
