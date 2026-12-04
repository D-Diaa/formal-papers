module

public import PaperLib.AlgebraicGeometry.FlagVarieties.FanoIncidence
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
public import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Hypersurface Incidence Subspaces, Smooth Locus, and Complete-Intersection Incidence

This module develops two-plane and complete-intersection hypersurface incidence geometry in
projective space over arbitrary fields `K`:

* **Two-plane Fano incidence subspaces** (`Module.Grassmannian`): boundary identities
  `fanoIncidenceSubspace 0 W = ⊥` and `fanoIncidenceSubspace d ⊥ = ⊤` (`0 < d`), anti-monotonicity,
  the intersection-sum law
  `fanoIncidenceSubspace d W₁ ⊔ fanoIncidenceSubspace d W₂ = fanoIncidenceSubspace d (W₁ ⊓ W₂)`
  for `0 < d`, exact incidence fiber and quotient dimensions for intersecting and disjoint pairs of
  linear subspaces, and expected codimension counts (`8` for cubic sixfolds with two `ℙ³`'s
  meeting at a point, and `20` for cubic eightfolds with two `ℙ⁴`'s meeting along a line).
* **Projective incidence loci and witnesses** (`MvPolynomial`): linear subspace embeddings
  `linearSubspaceProj`, equivalence with `fanoIncidenceSubspace` over infinite fields, the smooth
  hypersurface locus `smoothHypersurfaceFormLocus`, the two-plane locus `twoLinearSubspacesPair`,
  the complete-intersection curve and disjoint line locus `completeIntersectionCurveLinePair`
  together with exact two-step complete-intersection Hilbert counts (giving
  `hilbertFun K 3 (Ideal.span {g₁, g₂}) 8 = 63` and expected codimension `32` for octic surfaces
  containing a `(3, 3)`-curve and a disjoint line), and concrete `ℂ` witnesses.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Module.Grassmannian

/-! ### 1. Two-plane Fano incidence subspaces and expected codimensions -/

section FanoTwoPlane

/-- In degree `0`, the Fano incidence subspace `fanoIncidenceSubspace 0 W` is trivial (`⊥`) for
every linear subspace `W ⊆ K^n`, including `W = ⊥`. -/
theorem fanoIncidenceSubspace_zero {K : Type*} [CommRing K] {n : ℕ}
    (W : Submodule K (Fin n → K)) :
    fanoIncidenceSubspace (K := K) (n := n) 0 W = ⊥ := by
  rw [eq_bot_iff]; intro F hF; rw [mem_fanoIncidenceSubspace_iff] at hF
  have h0 := congrArg Subtype.val (hF 0 (fun _ ↦ 0))
  rw [coe_fanoFrameRestrict_apply, ZeroMemClass.coe_zero] at h0
  have hdeg : F.1.totalDegree = 0 := by
    by_cases hFz : F.1 = 0
    · simp [hFz]
    · exact F.2.totalDegree hFz
  have hc : F.1 = MvPolynomial.C (F.1.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hc, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h0
  have hc0 : F.1.coeff 0 = 0 := by
    simpa using congrArg (fun p : MvPolynomial (Fin 1) K ↦ p.coeff 0) h0
  ext1; rw [hc, hc0, map_zero, ZeroMemClass.coe_zero]

private theorem aeval_zero_of_isHomogeneous_pos {K σ τ : Type*} [CommRing K] [CommSemiring τ]
    [Algebra K τ] {d : ℕ} (hd : 0 < d) {f : MvPolynomial σ K} (hf : f.IsHomogeneous d) :
    MvPolynomial.aeval (0 : σ → τ) f = 0 := by
  classical
  rw [f.as_sum, map_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial]
  have hsdeg : Finsupp.weight (1 : σ → ℕ) s = d := hf (MvPolynomial.mem_support_iff.mp hs)
  have hsne : s ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hsdeg; omega
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hsne
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi))

/-- In any positive degree `0 < d`, every homogeneous polynomial vanishes at `0`, so
`fanoIncidenceSubspace d ⊥ = ⊤`. -/
theorem fanoIncidenceSubspace_bot_of_pos {K : Type*} [CommRing K] {n d : ℕ} (hd : 0 < d) :
    fanoIncidenceSubspace (K := K) (n := n) d ⊥ = ⊤ := by
  rw [eq_top_iff]; intro F _; rw [mem_fanoIncidenceSubspace_iff]; intro r u
  ext1; rw [coe_fanoFrameRestrict_apply, ZeroMemClass.coe_zero]
  have hu : (fun q : Fin n ↦ ∑ i : Fin (r + 1), (u i : Fin n → K) q •
      (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) K)) = 0 := by
    ext1 q; exact Finset.sum_eq_zero fun i _ ↦ by simp [(Submodule.mem_bot K).mp (u i).2]
  rw [hu]; exact aeval_zero_of_isHomogeneous_pos hd F.2

/-- Inclusion-reversing monotonicity of `fanoIncidenceSubspace d`. -/
theorem fanoIncidenceSubspace_antitone {K : Type*} [CommRing K] {n : ℕ} (d : ℕ) :
    Antitone (fanoIncidenceSubspace (K := K) (n := n) d) := by
  intro W₁ W₂ hle F hF; rw [mem_fanoIncidenceSubspace_iff] at hF ⊢
  intro r u; exact hF r fun i ↦ ⟨(u i : Fin n → K), hle (u i).2⟩

private lemma exists_sub_compl_of_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W₀ W₁ : Submodule K V} (h : W₀ ≤ W₁) :
    ∃ A : Submodule K V, W₀ ⊔ A = W₁ ∧ W₀ ⊓ A = ⊥ := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W₀.comap W₁.subtype)
  refine ⟨C.map W₁.subtype, ?_, ?_⟩
  · have hm := congrArg (Submodule.map W₁.subtype) hC.sup_eq_top
    rwa [Submodule.map_sup, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_of_le_right h, Submodule.map_top, Submodule.range_subtype] at hm
  · have hm := congrArg (Submodule.map W₁.subtype) hC.inf_eq_bot
    rwa [Submodule.map_inf _ (Submodule.injective_subtype W₁), Submodule.map_comap_eq,
      Submodule.range_subtype, inf_of_le_right h, Submodule.map_bot] at hm

private lemma span_coe_basis {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (b : Module.Basis ι K W) :
    Submodule.span K (Set.range fun i ↦ (b i : V)) = W := by
  change Submodule.span K (Set.range (W.subtype ∘ ⇑b)) = W
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private lemma exists_fourWayBasis {K : Type*} [Field K] {n : ℕ}
    (W₁ W₂ : Submodule K (Fin n → K)) :
    ∃ (d₀ d₁ d₂ d₃ : ℕ)
      (b : Module.Basis (Fin d₀ ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₃) K (Fin n → K)),
      (∀ i : Fin d₀, b (.inl i) ∈ W₁ ⊓ W₂) ∧
      (Submodule.span K (Set.range fun p : Fin d₀ ⊕ Fin d₁ ↦
        Sum.elim (fun i ↦ b (.inl i)) (fun i ↦ b (.inr (.inl i))) p) = W₁) ∧
      (Submodule.span K (Set.range fun p : Fin d₀ ⊕ Fin d₂ ↦
        Sum.elim (fun i ↦ b (.inl i)) (fun i ↦ b (.inr (.inr (.inl i)))) p) = W₂) := by
  let W₀ := W₁ ⊓ W₂
  obtain ⟨A₁, hW₀A₁, hW₀A₁_inf⟩ := exists_sub_compl_of_le (inf_le_left : W₀ ≤ W₁)
  obtain ⟨A₂, hW₀A₂, hW₀A₂_inf⟩ := exists_sub_compl_of_le (inf_le_right : W₀ ≤ W₂)
  obtain ⟨A₃, hA₃⟩ := Submodule.exists_isCompl (W₁ ⊔ W₂)
  let b₀ := Module.finBasis K W₀; let b₁ := Module.finBasis K A₁
  let b₂ := Module.finBasis K A₂; let b₃ := Module.finBasis K A₃
  let u₀ : Fin (Module.finrank K W₀) → Fin n → K := fun i ↦ (b₀ i : Fin n → K)
  let u₁ : Fin (Module.finrank K A₁) → Fin n → K := fun i ↦ (b₁ i : Fin n → K)
  let u₂ : Fin (Module.finrank K A₂) → Fin n → K := fun i ↦ (b₂ i : Fin n → K)
  let u₃ : Fin (Module.finrank K A₃) → Fin n → K := fun i ↦ (b₃ i : Fin n → K)
  let u := Sum.elim u₀ (Sum.elim u₁ (Sum.elim u₂ u₃))
  have hs₀ : Submodule.span K (Set.range u₀) = W₀ := span_coe_basis b₀
  have hs₁ : Submodule.span K (Set.range u₁) = A₁ := span_coe_basis b₁
  have hs₂ : Submodule.span K (Set.range u₂) = A₂ := span_coe_basis b₂
  have hs₃ : Submodule.span K (Set.range u₃) = A₃ := span_coe_basis b₃
  have hW₁A₂_inf : W₁ ⊓ A₂ = ⊥ := eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦
    hW₀A₂_inf.le ⟨⟨hx₁, hW₀A₂ ▸ Submodule.mem_sup_right hx₂⟩, hx₂⟩
  have hspan_W₁ : Submodule.span K (Set.range (Sum.elim u₀ u₁)) = W₁ := by
    rw [show Set.range (Sum.elim u₀ u₁) = Set.range u₀ ∪ Set.range u₁ by ext; simp,
      Submodule.span_union, hs₀, hs₁, hW₀A₁]
  have hspan_W₂ : Submodule.span K (Set.range (Sum.elim u₀ u₂)) = W₂ := by
    rw [show Set.range (Sum.elim u₀ u₂) = Set.range u₀ ∪ Set.range u₂ by ext; simp,
      Submodule.span_union, hs₀, hs₂, hW₀A₂]
  have hspan_all : Submodule.span K (Set.range u) = ⊤ := by
    rw [show Set.range u = Set.range u₀ ∪ (Set.range u₁ ∪ (Set.range u₂ ∪ Set.range u₃)) by
      simp [u]]
    simp only [Submodule.span_union, hs₀, hs₁, hs₂, hs₃]
    calc W₀ ⊔ (A₁ ⊔ (A₂ ⊔ A₃)) = ((W₀ ⊔ A₁) ⊔ (W₀ ⊔ A₂)) ⊔ A₃ := by ac_rfl
      _ = (W₁ ⊔ W₂) ⊔ A₃ := by rw [hW₀A₁, hW₀A₂]
      _ = ⊤ := hA₃.sup_eq_top
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
    simp only [u, Sum.elim_inl, Sum.elim_inr] at hc
    let v₀ := ∑ i, c (.inl i) • u₀ i; let v₁ := ∑ i, c (.inr (.inl i)) • u₁ i
    let v₂ := ∑ i, c (.inr (.inr (.inl i))) • u₂ i
    let v₃ := ∑ i, c (.inr (.inr (.inr i))) • u₃ i
    have hv₀ : v₀ ∈ W₀ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₀ i).2
    have hv₁ : v₁ ∈ A₁ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₁ i).2
    have hv₂ : v₂ ∈ A₂ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₂ i).2
    have hv₃ : v₃ ∈ A₃ := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₃ i).2
    have hc0 : v₀ + v₁ + v₂ + v₃ = 0 := by rw [← add_assoc, ← add_assoc] at hc; exact hc
    have hv₀₁ : v₀ + v₁ ∈ W₁ :=
      Submodule.add_mem _ hv₀.1 (hW₀A₁ ▸ Submodule.mem_sup_right hv₁)
    have hv₀₁₂ : v₀ + v₁ + v₂ ∈ W₁ ⊔ W₂ := Submodule.add_mem _ (Submodule.mem_sup_left hv₀₁)
      (Submodule.mem_sup_right (hW₀A₂ ▸ Submodule.mem_sup_right hv₂))
    have hv₃_zero : v₃ = 0 := (Submodule.mem_bot K).mp <| hA₃.inf_eq_bot ▸
      ⟨(eq_neg_of_add_eq_zero_right hc0).symm ▸ (W₁ ⊔ W₂).neg_mem hv₀₁₂, hv₃⟩
    have hc₂ : v₀ + v₁ + v₂ = 0 := by simpa [hv₃_zero] using hc0
    have hv₂_zero : v₂ = 0 := (Submodule.mem_bot K).mp <| hW₁A₂_inf ▸
      ⟨(eq_neg_of_add_eq_zero_right hc₂).symm ▸ W₁.neg_mem hv₀₁, hv₂⟩
    have hc₁ : v₀ + v₁ = 0 := by simpa [hv₂_zero] using hc₂
    have hv₁_zero : v₁ = 0 := (Submodule.mem_bot K).mp <| hW₀A₁_inf ▸
      ⟨(eq_neg_of_add_eq_zero_right hc₁).symm ▸ W₀.neg_mem hv₀, hv₁⟩
    have hv₀_zero : v₀ = 0 := by simpa [hv₁_zero] using hc₁
    rintro (i | i | i | i)
    · exact (Fintype.linearIndependent_iff.mp (b₀.linearIndependent.map' _ W₀.ker_subtype))
        _ hv₀_zero i
    · exact (Fintype.linearIndependent_iff.mp (b₁.linearIndependent.map' _ A₁.ker_subtype))
        _ hv₁_zero i
    · exact (Fintype.linearIndependent_iff.mp (b₂.linearIndependent.map' _ A₂.ker_subtype))
        _ hv₂_zero i
    · exact (Fintype.linearIndependent_iff.mp (b₃.linearIndependent.map' _ A₃.ker_subtype))
        _ hv₃_zero i
  let b := Module.Basis.mk hli hspan_all.ge
  exact ⟨_, _, _, _, b, fun i ↦ by simp [b, u, u₀], by simpa [b, u] using hspan_W₁,
    by simpa [b, u] using hspan_W₂⟩

private lemma basisCoordEquiv_eval {K ι : Type*} [Field K] {n : ℕ} [Fintype ι]
    (b : Module.Basis ι K (Fin n → K)) :
    let φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial ι K :=
      MvPolynomial.aeval fun q ↦ ∑ j : ι, b j q • MvPolynomial.X j
    let ψ : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin n) K :=
      MvPolynomial.aeval fun j ↦ ∑ q : Fin n, b.equivFun (Pi.single q 1) j • MvPolynomial.X q
    (∀ P, ψ (φ P) = P) ∧ (∀ Q, φ (ψ Q) = Q) := by
  classical
  intro φ ψ
  refine ⟨fun P ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext (f := ψ.comp φ) (g := .id K _)
      fun q ↦ ?_) P,
    fun Q ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext (f := φ.comp ψ) (g := .id K _)
      fun j ↦ ?_) Q⟩
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, MvPolynomial.aeval_X, map_sum,
      map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoord (q' : Fin n) :
        ∑ j : ι, b j q * b.equivFun (Pi.single q' 1) j = Pi.single (M := fun _ ↦ K) q' 1 q := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
        congrFun (b.sum_equivFun (Pi.single q' 1)) q
    simp_rw [← Finset.sum_smul, hcoord]
    rw [Finset.sum_eq_single q (fun q' _ hq'q ↦ by simp [Pi.single_eq_of_ne' hq'q])
      (fun hm ↦ (hm (Finset.mem_univ q)).elim)]
    simp
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, MvPolynomial.aeval_X, map_sum,
      map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoord (j' : ι) :
        ∑ q : Fin n, b.equivFun (Pi.single q 1) j * b j' q = if j' = j then (1 : K) else 0 := by
      have hv : b j' = ∑ q : Fin n, b j' q • Pi.single (M := fun _ ↦ K) q 1 := by
        ext1 q; simp [Finset.sum_apply, Pi.single_apply]
      have hlin := congrArg (fun x ↦ b.equivFun x j) hv
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Module.Basis.equivFun_self] at hlin
      simpa [mul_comm, eq_comm] using hlin.symm
    simp_rw [← Finset.sum_smul, hcoord]
    rw [Finset.sum_eq_single j (fun j' _ hj'j ↦ by simp [hj'j])
      (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
    simp

private lemma aeval_basisCoordSymm_linear {K ι : Type*} [Field K] {n r : ℕ}
    [Finite ι] (b : Module.Basis ι K (Fin n → K)) (v : Fin (r + 1) → Fin n → K) (j : ι) :
    MvPolynomial.aeval (fun q ↦ ∑ i : Fin (r + 1),
        v i q • (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) K))
      (MvPolynomial.aeval (fun j' ↦ ∑ q : Fin n, b.equivFun (Pi.single q 1) j' •
        (MvPolynomial.X q : MvPolynomial (Fin n) K)) (MvPolynomial.X j : MvPolynomial ι K)) =
      ∑ i : Fin (r + 1), b.equivFun (v i) j • MvPolynomial.X i := by
  classical
  have := Fintype.ofFinite ι
  simp only [MvPolynomial.aeval_X, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : ∑ q : Fin n, v i q * b.equivFun (Pi.single q 1) j = b.equivFun (v i) j := by
    have hv : v i = ∑ q : Fin n, v i q • Pi.single (M := fun _ ↦ K) q 1 := by
      ext1 q; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp [map_smul, Module.Basis.equivFun_apply]
  rw [← hvi, Finset.sum_smul]; exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]

private lemma aeval_linear_sum_isHomogeneous {K σ τ : Type*} [Field K] [Fintype τ] {d : ℕ}
    (c : σ → τ → K) {P : MvPolynomial σ K} (hP : P.IsHomogeneous d) :
    (MvPolynomial.aeval (fun i ↦ ∑ j : τ, c i j • (MvPolynomial.X j : MvPolynomial τ K))
      P).IsHomogeneous d := by
  simpa only [one_mul] using hP.aeval _ fun i ↦ (MvPolynomial.mem_homogeneousSubmodule 1 _).mp <|
    Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X K _)

private lemma mem_fano_of_basisEval_zero {K ι : Type*} [Field K] {n d : ℕ}
    [Finite ι] (b : Module.Basis ι K (Fin n → K))
    {W : Submodule K (Fin n → K)} {σ : Type*} (u : σ → ι)
    (hspan : Submodule.span K (Set.range (fun i ↦ b (u i))) = W)
    {P : MvPolynomial ι K} (hPd : P.IsHomogeneous d)
    (hvan : ∀ s ∈ P.support, ∃ j : ι, (∀ i, u i ≠ j) ∧ s j ≠ 0) :
    (⟨MvPolynomial.aeval (fun j ↦ ∑ q : Fin n, b.equivFun (Pi.single q 1) j •
        (MvPolynomial.X q : MvPolynomial (Fin n) K)) P,
      aeval_linear_sum_isHomogeneous (fun j q ↦ b.equivFun (Pi.single q 1) j) hPd⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) K d) ∈ fanoIncidenceSubspace d W := by
  classical
  have := Fintype.ofFinite ι
  rw [mem_fanoIncidenceSubspace_iff]; intro r v; ext1
  rw [coe_fanoFrameRestrict_apply, ZeroMemClass.coe_zero]
  let f₁ : ι → MvPolynomial (Fin n) K :=
    fun j' ↦ ∑ q : Fin n, b.equivFun (Pi.single q 1) j' • MvPolynomial.X q
  let f₂ : Fin n → MvPolynomial (Fin (r + 1)) K :=
    fun q ↦ ∑ i : Fin (r + 1), (v i : Fin n → K) q • MvPolynomial.X i
  change MvPolynomial.aeval f₂ (MvPolynomial.aeval f₁ P) = 0
  rw [P.as_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
  obtain ⟨j, hj_out, hjs⟩ := hvan s hs
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
  have hzero : MvPolynomial.aeval f₂ (f₁ j) = 0 := by
    rw [← MvPolynomial.aeval_X (R := K) f₁ j]
    change MvPolynomial.aeval f₂ (MvPolynomial.aeval f₁ (MvPolynomial.X j)) = 0
    rw [aeval_basisCoordSymm_linear]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hvi : (v i : Fin n → K) ∈ Submodule.span K (Set.range fun k ↦ b (u k)) :=
      hspan.symm ▸ (v i).2
    have hcoord : b.equivFun (v i : Fin n → K) j = 0 :=
      Submodule.span_induction (p := fun y _ ↦ b.equivFun y j = 0)
        (fun _ hx ↦ by
          obtain ⟨k, rfl⟩ := hx
          rw [Module.Basis.equivFun_self]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (hj_out k))
        (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add, Pi.add_apply, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, hx, mul_zero]) hvi
    simp [hcoord]
  simp_rw [map_pow]
  rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hjs) (by rw [hzero, zero_pow hjs]), mul_zero]

private lemma mem_support_sum_monomial_mem {K σ : Type*} [CommRing K]
    {P : MvPolynomial σ K} {S : Finset (σ →₀ ℕ)} {s : σ →₀ ℕ}
    (hs : s ∈ (∑ t ∈ S, MvPolynomial.monomial t (P.coeff t)).support) : s ∈ S := by
  classical
  by_contra hns
  have hc0 : (∑ t ∈ S, MvPolynomial.monomial t (P.coeff t)).coeff s = 0 := by
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun hts ↦ absurd (hts ▸ ht) hns
  exact MvPolynomial.mem_support_iff.mp hs hc0

/-- **Two-plane Fano incidence sum-intersection law**: in any positive degree `0 < d` over a
field `K`, the sum of the Fano incidence subspaces of two linear subspaces `W₁, W₂ ⊆ K^n` equals
the Fano incidence subspace of their intersection:
`fanoIncidenceSubspace d W₁ ⊔ fanoIncidenceSubspace d W₂ = fanoIncidenceSubspace d (W₁ ⊓ W₂)`. -/
theorem fanoIncidenceSubspace_sup_eq_inf {K : Type*} [Field K] {n d : ℕ} (hd : 0 < d)
    (W₁ W₂ : Submodule K (Fin n → K)) :
    fanoIncidenceSubspace d W₁ ⊔ fanoIncidenceSubspace d W₂ =
      fanoIncidenceSubspace d (W₁ ⊓ W₂) := by
  classical
  refine le_antisymm (sup_le (fanoIncidenceSubspace_antitone d inf_le_left)
      (fanoIncidenceSubspace_antitone d inf_le_right)) fun F hF ↦ ?_
  obtain ⟨d₀, d₁, d₂, d₃, b, hb₀, hspan₁, hspan₂⟩ := exists_fourWayBasis W₁ W₂
  let ι := Fin d₀ ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₃
  let φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval fun q ↦ ∑ j : ι, b j q • MvPolynomial.X j
  let ψ : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun j ↦ ∑ q : Fin n, b.equivFun (Pi.single q 1) j • MvPolynomial.X q
  obtain ⟨hψφ, _⟩ := basisCoordEquiv_eval b
  have hψ_hom {Q : MvPolynomial ι K} (hQ : Q.IsHomogeneous d) : (ψ Q).IsHomogeneous d :=
    aeval_linear_sum_isHomogeneous (fun j q ↦ b.equivFun (Pi.single q 1) j) hQ
  let P : MvPolynomial ι K := φ F.1
  have hP_hom : P.IsHomogeneous d := aeval_linear_sum_isHomogeneous (fun q j ↦ b j q) F.2
  have hP_no_pure0 : ∀ s ∈ P.support, ∃ j : Fin d₁ ⊕ Fin d₂ ⊕ Fin d₃, s (.inr j) ≠ 0 := by
    intro s hs; by_contra hnone; push Not at hnone
    have hsdeg : Finsupp.weight (1 : ι → ℕ) s = d := hP_hom (MvPolynomial.mem_support_iff.mp hs)
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hsdeg; omega
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hs_ne
    rcases k with i₀ | j
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
      let e₀ : Fin (r + 1) ≃ Fin d₀ := (Fin.castOrderIso hr.symm).toEquiv
      let u₀ : Fin (r + 1) → ↥(W₁ ⊓ W₂) := fun i ↦ ⟨b (.inl (e₀ i)), hb₀ (e₀ i)⟩
      rw [mem_fanoIncidenceSubspace_iff] at hF
      have hF0 := congrArg Subtype.val (hF r u₀)
      rw [coe_fanoFrameRestrict_apply, ZeroMemClass.coe_zero] at hF0
      let f₀ : ι → MvPolynomial (Fin (r + 1)) K :=
        Sum.elim (fun i ↦ MvPolynomial.X (e₀.symm i)) (fun _ ↦ 0)
      let π₀ : MvPolynomial ι K →ₐ[K] MvPolynomial (Fin (r + 1)) K := MvPolynomial.aeval f₀
      have hcomp : π₀.comp φ = MvPolynomial.aeval fun q ↦ ∑ i : Fin (r + 1),
          (u₀ i : Fin n → K) q • (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) K) := by
        refine MvPolynomial.algHom_ext fun q ↦ ?_
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, Fintype.sum_sum_type]
        simp_rw [map_smul, π₀, MvPolynomial.aeval_X, f₀, Sum.elim_inl, Sum.elim_inr, smul_zero,
          Finset.sum_const_zero, add_zero]
        exact Fintype.sum_equiv e₀.symm
          (fun i ↦ b (.inl i) q • (MvPolynomial.X (e₀.symm i) : MvPolynomial (Fin (r + 1)) K))
          (fun i ↦ (u₀ i : Fin n → K) q • MvPolynomial.X i) fun i ↦ by simp [u₀]
      have hπ₀P : π₀ P = 0 := by change (π₀.comp φ) F.1 = 0; rw [hcomp]; exact hF0
      let mk₀ (x : ι →₀ ℕ) : Fin (r + 1) →₀ ℕ := (Finsupp.onFinset Finset.univ
        (fun i ↦ x (.inl i)) (fun _ _ ↦ Finset.mem_univ _)).equivMapDomain e₀.symm
      have hcoeff_t₀ : (π₀ P).coeff (mk₀ s) = P.coeff s := by
        conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hterm (x : ι →₀ ℕ) (_ : x ∈ P.support) :
            (π₀ (MvPolynomial.monomial x (P.coeff x))).coeff (mk₀ s) =
              if x = s then P.coeff s else 0 := by
          change (MvPolynomial.aeval f₀ (MvPolynomial.monomial x (P.coeff x))).coeff (mk₀ s) = _
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          by_cases hxr : ∃ j'' : Fin d₁ ⊕ Fin d₂ ⊕ Fin d₃, x (.inr j'') ≠ 0
          · obtain ⟨j'', hj''⟩ := hxr
            have hprod : (x.prod fun j' k ↦ f₀ j' ^ k) = 0 :=
              Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj'') (by simp [f₀, zero_pow hj''])
            have hne : x ≠ s := fun hxs ↦ by rw [hxs] at hj''; exact hj'' (hnone j'')
            rw [hprod, mul_zero]; simp [hne]
          · push Not at hxr
            have hsub : x.support ⊆ Finset.image Sum.inl Finset.univ := fun a ha ↦ by
              rcases a with a₀ | a₁
              · exact Finset.mem_image.mpr ⟨a₀, Finset.mem_univ _, rfl⟩
              · exact absurd (hxr a₁) (Finsupp.mem_support_iff.mp ha)
            have hprod : (x.prod fun j' k ↦ f₀ j' ^ k) = MvPolynomial.monomial (mk₀ x) (1 : K) := by
              rw [Finsupp.prod, Finset.prod_subset hsub fun a _ ha ↦ by
                  simp [Finsupp.notMem_support_iff.mp ha],
                Finset.prod_image (fun a _ b _ hab ↦ Sum.inl.inj hab)]
              simp only [f₀, Sum.elim_inl]
              rw [Fintype.prod_equiv e₀.symm _ (fun i ↦ MvPolynomial.X i ^ mk₀ x i) fun i ↦ by
                  simp [mk₀, Finsupp.equivMapDomain_apply],
                MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
              exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
                rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
            have heq_iff : mk₀ x = mk₀ s ↔ x = s := ⟨fun h ↦ by
              ext a; rcases a with a₀ | a₁
              · simpa [mk₀, Finsupp.equivMapDomain_apply] using Finsupp.ext_iff.mp h (e₀.symm a₀)
              · rw [hxr a₁, hnone a₁], fun h ↦ by subst h; rfl⟩
            simp only [heq_iff]; split_ifs with hxs <;> simp [hxs]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [hs, ↓reduceIte]
      have hzero := congrArg (fun p : MvPolynomial (Fin (r + 1)) K ↦ p.coeff (mk₀ s)) hπ₀P
      rw [hcoeff_t₀, AddMonoidAlgebra.coeff_zero] at hzero
      exact MvPolynomial.mem_support_iff.mp hs hzero
    · exact absurd (hnone j) hk
  let S₁ := P.support.filter fun s ↦ ∃ k : Fin d₂ ⊕ Fin d₃, s (.inr (.inr k)) ≠ 0
  let S₂ := P.support.filter fun s ↦ ∀ k : Fin d₂ ⊕ Fin d₃, s (.inr (.inr k)) = 0
  let P₁ : MvPolynomial ι K := ∑ s ∈ S₁, MvPolynomial.monomial s (P.coeff s)
  let P₂ : MvPolynomial ι K := ∑ s ∈ S₂, MvPolynomial.monomial s (P.coeff s)
  have hP_split : P = P₁ + P₂ := by
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ ⟨k, hk⟩ h2 ↦ hk (h2 k)
    have hunion : S₁ ∪ S₂ = P.support := by
      ext s; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hs ↦ ?_⟩
      by_cases h : ∃ k : Fin d₂ ⊕ Fin d₃, s (.inr (.inr k)) ≠ 0
      · exact Or.inl ⟨hs, h⟩
      · push Not at h; exact Or.inr ⟨hs, h⟩
    conv_lhs => rw [P.as_sum, ← hunion, Finset.sum_union hdisj]
  have hP₁_hom : P₁.IsHomogeneous d := MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦
    MvPolynomial.isWeightedHomogeneous_monomial 1 s _
      (hP_hom (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hs).1))
  have hP₂_hom : P₂.IsHomogeneous d := MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦
    MvPolynomial.isWeightedHomogeneous_monomial 1 s _
      (hP_hom (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hs).1))
  have hspan₁' : Submodule.span K
      (Set.range fun i ↦ b (Sum.elim Sum.inl (fun i ↦ .inr (.inl i)) i)) = W₁ := by
    convert hspan₁ using 3; ext (i | i) <;> rfl
  have hspan₂' : Submodule.span K
      (Set.range fun i ↦ b (Sum.elim Sum.inl (fun i ↦ .inr (.inr (.inl i))) i)) = W₂ := by
    convert hspan₂ using 3; ext (i | i) <;> rfl
  have hF₁ := mem_fano_of_basisEval_zero b (Sum.elim Sum.inl (fun i ↦ .inr (.inl i))) hspan₁'
    hP₁_hom fun s hs ↦ by
      obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp (mem_support_sum_monomial_mem hs)
      refine ⟨.inr (.inr k), ?_, hk⟩; rintro (a | a) <;> simp
  have hF₂ := mem_fano_of_basisEval_zero b (Sum.elim Sum.inl (fun i ↦ .inr (.inr (.inl i)))) hspan₂'
    hP₂_hom fun s hs ↦ by
      obtain ⟨hsP, hk⟩ := Finset.mem_filter.mp (mem_support_sum_monomial_mem hs)
      obtain ⟨i₁ | k', hj⟩ := hP_no_pure0 s hsP
      · refine ⟨.inr (.inl i₁), ?_, hj⟩; rintro (a | a) <;> simp
      · exact absurd (hk k') hj
  have hF_eq : F = ⟨ψ P₁, hψ_hom hP₁_hom⟩ + ⟨ψ P₂, hψ_hom hP₂_hom⟩ := Subtype.ext <| by
    change F.1 = ψ P₁ + ψ P₂; rw [← map_add, ← hP_split, hψφ]
  rw [hF_eq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hF₁) (Submodule.mem_sup_right hF₂)

private lemma finrank_homogeneousSubmodule_of_pos {K : Type*} [Field K] {n d : ℕ} (hn : 0 < n) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K d) = (n - 1 + d).choose d := by
  have hn1 : n - 1 + 1 = n := by omega
  conv_lhs => rw [← hn1]
  rw [finrank_homogeneousSubmodule_fin_succ, Nat.add_comm d (n - 1), Nat.choose_symm_add]

private lemma choose_le_finrank_homogeneousSubmodule {K : Type*} [Field K] {n d r : ℕ}
    (W : Submodule K (Fin n → K)) (hW : Module.finrank K W = r + 1) :
    (d + r).choose r ≤ (n - 1 + d).choose d := by
  have hn : 0 < n := by have := W.finrank_le; rw [hW, Module.finrank_fin_fun] at this; omega
  let b := Module.finBasisOfFinrankEq K W hW
  have hb : LinearIndependent K fun i ↦ (b i : Fin n → K) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  have hrng : Module.finrank K (LinearMap.range (fanoFrameRestrict d fun i ↦ (b i : Fin n → K))) =
      (d + r).choose r := by
    rw [LinearMap.range_eq_top.mpr (fanoFrameRestrict_surjective d hb), finrank_top,
      finrank_homogeneousSubmodule_fin_succ]
  have hadd := LinearMap.finrank_range_add_finrank_ker
    (fanoFrameRestrict d fun i ↦ (b i : Fin n → K))
  rw [hrng, finrank_homogeneousSubmodule_of_pos hn] at hadd
  omega

/-- Over any field `K` (`0 < d`), the quotient codimension of
`fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂` in `Pol_d(K^n)` equals
`(d + k₁).choose k₁ + (d + k₂).choose k₂ - (d + m).choose m`. -/
theorem finrank_quotient_inf_fanoIncidenceSubspace_eq {K : Type*} [Field K] {n d k₁ k₂ m : ℕ}
    (hd : 0 < d) {W₁ W₂ : Submodule K (Fin n → K)}
    (hW₁ : Module.finrank K W₁ = k₁ + 1) (hW₂ : Module.finrank K W₂ = k₂ + 1)
    (hW₁₂ : Module.finrank K ↥(W₁ ⊓ W₂) = m + 1) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K d ⧸
        (fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂)) =
      (d + k₁).choose k₁ + (d + k₂).choose k₂ - (d + m).choose m := by
  have hn : 0 < n := by have := W₁.finrank_le; rw [hW₁, Module.finrank_fin_fun] at this; omega
  have hquot := Submodule.finrank_quotient_add_finrank
    (fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂)
  have h1 := finrank_fanoIncidenceSubspace (K := K) d ⟨W₁, hW₁⟩
  have h2 := finrank_fanoIncidenceSubspace (K := K) d ⟨W₂, hW₂⟩
  have h0 := finrank_fanoIncidenceSubspace (K := K) d ⟨W₁ ⊓ W₂, hW₁₂⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (fanoIncidenceSubspace d W₁) (fanoIncidenceSubspace d W₂)
  rw [fanoIncidenceSubspace_sup_eq_inf hd W₁ W₂] at hadd
  have hc1 := choose_le_finrank_homogeneousSubmodule (d := d) W₁ hW₁
  have hc2 := choose_le_finrank_homogeneousSubmodule (d := d) W₂ hW₂
  have hc0 := choose_le_finrank_homogeneousSubmodule (d := d) (W₁ ⊓ W₂) hW₁₂
  have hmono : Module.finrank K (fanoIncidenceSubspace (K := K) d W₁) ≤
      Module.finrank K (fanoIncidenceSubspace (K := K) d (W₁ ⊓ W₂)) :=
    Submodule.finrank_mono (fanoIncidenceSubspace_antitone d inf_le_left)
  dsimp only at h1 h2 h0; rw [h1, h0] at hmono; rw [h1, h2, h0] at hadd
  rw [finrank_homogeneousSubmodule_of_pos hn] at hquot; omega

/-- Over any field `K` (`0 < d`), if `W₁, W₂ ⊆ K^n` have dimensions `k₁ + 1`, `k₂ + 1` and meet
in dimension `m + 1`, then `fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂` has
dimension `(n - 1 + d).choose d - ((d + k₁).choose k₁ + (d + k₂).choose k₂ - (d + m).choose m)`. -/
theorem finrank_inf_fanoIncidenceSubspace_eq {K : Type*} [Field K] {n d k₁ k₂ m : ℕ}
    (hd : 0 < d) {W₁ W₂ : Submodule K (Fin n → K)}
    (hW₁ : Module.finrank K W₁ = k₁ + 1) (hW₂ : Module.finrank K W₂ = k₂ + 1)
    (hW₁₂ : Module.finrank K ↥(W₁ ⊓ W₂) = m + 1) :
    Module.finrank K ↥(fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂) =
      (n - 1 + d).choose d -
        ((d + k₁).choose k₁ + (d + k₂).choose k₂ - (d + m).choose m) := by
  have hn : 0 < n := by have := W₁.finrank_le; rw [hW₁, Module.finrank_fin_fun] at this; omega
  have hquot := Submodule.finrank_quotient_add_finrank
    (fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂)
  rw [finrank_homogeneousSubmodule_of_pos hn,
    finrank_quotient_inf_fanoIncidenceSubspace_eq hd hW₁ hW₂ hW₁₂] at hquot
  omega

/-- Disjoint projective subspaces (`W₁ ⊓ W₂ = ⊥`) impose codimension
`(d + k₁).choose k₁ + (d + k₂).choose k₂` in `Pol_d(K^n)` for any `0 < d`. -/
theorem finrank_quotient_inf_fanoIncidenceSubspace_disjoint {K : Type*} [Field K] {n d k₁ k₂ : ℕ}
    (hd : 0 < d) {W₁ W₂ : Submodule K (Fin n → K)}
    (hW₁ : Module.finrank K W₁ = k₁ + 1) (hW₂ : Module.finrank K W₂ = k₂ + 1)
    (hW₁₂ : W₁ ⊓ W₂ = ⊥) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K d ⧸
        (fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂)) =
      (d + k₁).choose k₁ + (d + k₂).choose k₂ := by
  have hn : 0 < n := by have := W₁.finrank_le; rw [hW₁, Module.finrank_fin_fun] at this; omega
  have hquot := Submodule.finrank_quotient_add_finrank
    (fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂)
  have h1 := finrank_fanoIncidenceSubspace (K := K) d ⟨W₁, hW₁⟩
  have h2 := finrank_fanoIncidenceSubspace (K := K) d ⟨W₂, hW₂⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (fanoIncidenceSubspace d W₁) (fanoIncidenceSubspace d W₂)
  rw [fanoIncidenceSubspace_sup_eq_inf hd W₁ W₂, hW₁₂, fanoIncidenceSubspace_bot_of_pos hd,
    finrank_top, finrank_homogeneousSubmodule_of_pos hn] at hadd
  have hc1 := choose_le_finrank_homogeneousSubmodule (d := d) W₁ hW₁
  have hc2 := choose_le_finrank_homogeneousSubmodule (d := d) W₂ hW₂
  dsimp only at h1 h2; rw [h1, h2] at hadd
  rw [finrank_homogeneousSubmodule_of_pos hn] at hquot; omega

/-- Disjoint projective subspaces (`W₁ ⊓ W₂ = ⊥`) impose independent incidence conditions in any
positive degree `0 < d`: `fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂` has dimension
`(n - 1 + d).choose d - ((d + k₁).choose k₁ + (d + k₂).choose k₂)`. -/
theorem finrank_inf_fanoIncidenceSubspace_disjoint {K : Type*} [Field K] {n d k₁ k₂ : ℕ}
    (hd : 0 < d) {W₁ W₂ : Submodule K (Fin n → K)}
    (hW₁ : Module.finrank K W₁ = k₁ + 1) (hW₂ : Module.finrank K W₂ = k₂ + 1)
    (hW₁₂ : W₁ ⊓ W₂ = ⊥) :
    Module.finrank K ↥(fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂) =
      (n - 1 + d).choose d - ((d + k₁).choose k₁ + (d + k₂).choose k₂) := by
  have hn : 0 < n := by have := W₁.finrank_le; rw [hW₁, Module.finrank_fin_fun] at this; omega
  have hquot := Submodule.finrank_quotient_add_finrank
    (fanoIncidenceSubspace d W₁ ⊓ fanoIncidenceSubspace d W₂)
  rw [finrank_homogeneousSubmodule_of_pos hn,
    finrank_quotient_inf_fanoIncidenceSubspace_disjoint hd hW₁ hW₂ hW₁₂] at hquot
  omega

/-- Parameter dimension of pairs of projective subspaces `(ℙ^{k₁}, ℙ^{k₂})` in `ℙ^{n-1}` meeting
along a fixed `ℙ^m`, equal to `dim Gr(m+1, n) + dim Gr(k₁-m, n-m-1) + dim Gr(k₂-m, n-m-1)`
given by `(m + 1) * (n - (m + 1)) + (k₁ - m) * (n - (k₁ + 1)) + (k₂ - m) * (n - (k₂ + 1))`. -/
def twoPlaneFlagParamDim (n k₁ k₂ m : ℕ) : ℕ :=
  (m + 1) * (n - (m + 1)) + (k₁ - m) * (n - (k₁ + 1)) + (k₂ - m) * (n - (k₂ + 1))

/-- Definitional unfolding of `twoPlaneFlagParamDim`. -/
theorem twoPlaneFlagParamDim_def (n k₁ k₂ m : ℕ) :
    twoPlaneFlagParamDim n k₁ k₂ m =
      (m + 1) * (n - (m + 1)) + (k₁ - m) * (n - (k₁ + 1)) + (k₂ - m) * (n - (k₂ + 1)) := by rfl

/-- Parameter dimension for pairs of `3`-planes in `ℙ⁷` meeting at a point: `31`. -/
@[simp]
theorem twoPlaneFlagParamDim_sixfold : twoPlaneFlagParamDim 8 3 3 0 = 31 := by decide

/-- Parameter dimension for pairs of `4`-planes in `ℙ⁹` meeting along a line: `46`. -/
@[simp]
theorem twoPlaneFlagParamDim_eightfold : twoPlaneFlagParamDim 10 4 4 1 = 46 := by decide

/-- Expected codimension in `|O_{ℙ^{n-1}}(d)|` of the locus of degree-`d` hypersurfaces containing
two linear subspaces `ℙ^{k₁}`, `ℙ^{k₂}` meeting along `ℙ^m`. -/
def expectedTwoPlaneIncidenceCodim (n k₁ k₂ m d : ℕ) : ℕ :=
  ((d + k₁).choose k₁ + (d + k₂).choose k₂ - (d + m).choose m) -
    twoPlaneFlagParamDim n k₁ k₂ m

/-- Definitional unfolding of `expectedTwoPlaneIncidenceCodim`. -/
theorem expectedTwoPlaneIncidenceCodim_def (n k₁ k₂ m d : ℕ) :
    expectedTwoPlaneIncidenceCodim n k₁ k₂ m d =
      ((d + k₁).choose k₁ + (d + k₂).choose k₂ - (d + m).choose m) -
        twoPlaneFlagParamDim n k₁ k₂ m := by rfl

/-- Expected codimension `8` (`39 - 31`) for smooth cubic sixfolds in `ℙ⁷` containing two `3`-planes
meeting at a point. -/
@[simp]
theorem expectedTwoPlaneIncidenceCodim_sixfold_cubic :
    expectedTwoPlaneIncidenceCodim 8 3 3 0 3 = 8 := by decide

/-- Expected codimension `20` (`66 - 46`) for smooth cubic eightfolds in `ℙ⁹` containing two
`4`-planes meeting along a line. -/
@[simp]
theorem expectedTwoPlaneIncidenceCodim_eightfold_cubic :
    expectedTwoPlaneIncidenceCodim 10 4 4 1 3 = 20 := by decide

end FanoTwoPlane

end Module.Grassmannian

/-! ### 2. Projective linear subspaces, smooth hypersurface locus, incidence loci, and witnesses -/

namespace MvPolynomial

section LinearSubspaceProj

variable {K : Type*} [Field K] {n : ℕ}

/-- Projective linear subspace `ℙ(W) ⊆ ℙ K (Fin n → K)` associated to a linear submodule
`W ≤ Fin n → K`. -/
def linearSubspaceProj (W : Submodule K (Fin n → K)) : Set (ℙ K (Fin n → K)) :=
  { p | p.submodule ≤ W }

/-- Definitional unfolding of `MvPolynomial.linearSubspaceProj`. -/
theorem linearSubspaceProj_def (W : Submodule K (Fin n → K)) :
    linearSubspaceProj W = { p | p.submodule ≤ W } := by rfl

/-- Membership characterization for `MvPolynomial.linearSubspaceProj`. -/
@[simp, grind =]
theorem mem_linearSubspaceProj_iff {W : Submodule K (Fin n → K)} {p : ℙ K (Fin n → K)} :
    p ∈ linearSubspaceProj W ↔ p.submodule ≤ W := by rfl

/-- Representative-vector membership characterization for `MvPolynomial.linearSubspaceProj`. -/
theorem mem_linearSubspaceProj_iff_rep {W : Submodule K (Fin n → K)} {p : ℙ K (Fin n → K)} :
    p ∈ linearSubspaceProj W ↔ p.rep ∈ W := by
  rw [mem_linearSubspaceProj_iff]
  conv_lhs => rw [← p.mk_rep, Projectivization.submodule_mk]
  rw [Submodule.span_le, Set.singleton_subset_iff]; rfl

/-- Homogeneous-coordinate membership criterion for `MvPolynomial.linearSubspaceProj`. -/
theorem mk_mem_linearSubspaceProj_iff {W : Submodule K (Fin n → K)}
    (v : Fin n → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ linearSubspaceProj W ↔ v ∈ W := by
  simp [mem_linearSubspaceProj_iff, Submodule.span_singleton_le_iff_mem]

/-- `linearSubspaceProj` preserves intersections. -/
@[simp]
theorem linearSubspaceProj_inf (W₁ W₂ : Submodule K (Fin n → K)) :
    linearSubspaceProj (W₁ ⊓ W₂) = linearSubspaceProj W₁ ∩ linearSubspaceProj W₂ := by
  ext p; simp only [mem_linearSubspaceProj_iff, le_inf_iff, Set.mem_inter_iff]

/-- The projective subspace attached to `⊥` is empty. -/
@[simp]
theorem linearSubspaceProj_bot : linearSubspaceProj (K := K) (n := n) ⊥ = ∅ := by
  ext p; simp only [mem_linearSubspaceProj_iff_rep, Set.mem_empty_iff_false, iff_false]
  exact fun hbot ↦ p.rep_ne_zero ((Submodule.mem_bot K).mp hbot)

/-- The projective subspace attached to `⊤` is `Set.univ`. -/
@[simp]
theorem linearSubspaceProj_top : linearSubspaceProj (K := K) (n := n) ⊤ = Set.univ := by
  ext p; simp

/-- `linearSubspaceProj W` is empty if and only if `W = ⊥`. -/
theorem linearSubspaceProj_eq_empty_iff (W : Submodule K (Fin n → K)) :
    linearSubspaceProj W = ∅ ↔ W = ⊥ := by
  refine ⟨fun hempty ↦ eq_bot_iff.mpr fun v hv ↦ ?_, fun hbot ↦ hbot ▸ linearSubspaceProj_bot⟩
  by_contra hv0
  have hmem : Projectivization.mk K v hv0 ∈ linearSubspaceProj W :=
    (mk_mem_linearSubspaceProj_iff v hv0).mpr hv
  rw [hempty] at hmem; exact hmem

private lemma mem_fanoIncidenceSubspace_of_eval_span_zero [Infinite K]
    {d r : ℕ} {F : homogeneousSubmodule (Fin n) K d} {u : Fin (r + 1) → Fin n → K}
    (hvan : ∀ v ∈ Submodule.span K (Set.range u), eval v F.1 = 0) :
    F ∈ Module.Grassmannian.fanoIncidenceSubspace d (Submodule.span K (Set.range u)) := by
  rw [Module.Grassmannian.fanoIncidenceSubspace_eq_ker_of_span_eq d rfl, LinearMap.mem_ker]
  ext1; rw [ZeroMemClass.coe_zero]
  refine funext (R := K) fun t ↦ ?_
  rw [map_zero]
  change eval t (Module.Grassmannian.fanoFrameRestrict d u F).1 = 0
  rw [Module.Grassmannian.coe_fanoFrameRestrict_apply, ← aeval_eq_eval, comp_aeval_apply]
  simp only [aeval_eq_eval]
  have hev : (fun q ↦ eval t (∑ i : Fin (r + 1), u i q • X i)) =
      ∑ i : Fin (r + 1), t i • u i := by
    ext1 q; simp [map_sum, mul_comm, Finset.sum_apply]
  rw [hev]
  exact hvan _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Over an infinite field `K` and in positive degree `0 < d`, a projective linear subspace
`linearSubspaceProj W` is contained in `F.1.hypersurfaceLocus` if and only if `F` belongs to
`Module.Grassmannian.fanoIncidenceSubspace d W`. -/
theorem linearSubspaceProj_subset_hypersurfaceLocus_iff [Infinite K] {d : ℕ} (hd : 0 < d)
    {W : Submodule K (Fin n → K)} {F : homogeneousSubmodule (Fin n) K d} :
    linearSubspaceProj W ⊆ F.1.hypersurfaceLocus ↔
      F ∈ Module.Grassmannian.fanoIncidenceSubspace d W := by
  constructor
  · intro hsub
    by_cases hW : W = ⊥
    · subst hW; rw [Module.Grassmannian.fanoIncidenceSubspace_bot_of_pos hd]
      exact Submodule.mem_top
    · have hfin : 0 < Module.finrank K W :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW)
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hfin.ne'
      let b := Module.finBasisOfFinrankEq K W hr
      have hb_span : Submodule.span K (Set.range fun i ↦ (b i : Fin n → K)) = W := by
        change Submodule.span K (Set.range (W.subtype ∘ ⇑b)) = W
        rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      rw [← hb_span]
      refine mem_fanoIncidenceSubspace_of_eval_span_zero fun v hv ↦ ?_
      by_cases hv0 : v = 0
      · rw [hv0]
        simpa [zero_pow hd.ne'] using (F.2 : F.1.IsHomogeneous d).eval_smul (0 : K) (0 : Fin n → K)
      · exact (mk_mem_hypersurfaceLocus_iff F.2 v hv0).mp
          (hsub ((mk_mem_linearSubspaceProj_iff v hv0).mpr (hb_span ▸ hv)))
  · intro hF p hp
    rw [Module.Grassmannian.mem_fanoIncidenceSubspace_iff] at hF
    have hF0 := congrArg Subtype.val (hF 0 (fun _ ↦ ⟨p.rep, mem_linearSubspaceProj_iff_rep.mp hp⟩))
    rw [Module.Grassmannian.coe_fanoFrameRestrict_apply, ZeroMemClass.coe_zero] at hF0
    have hev : eval p.rep F.1 = 0 := by
      have h1 := congrArg (eval (fun _ : Fin 1 ↦ (1 : K))) hF0
      rw [map_zero, ← aeval_eq_eval, comp_aeval_apply] at h1
      simp only [aeval_eq_eval] at h1
      have harg : (fun q : Fin n ↦ eval (fun _ : Fin 1 ↦ (1 : K))
          (∑ i : Fin 1, (p.rep q : K) • X i)) = p.rep := by ext1 q; simp
      rwa [harg] at h1
    exact (mem_hypersurfaceLocus_iff_eval_rep F.2 p).mpr hev

end LinearSubspaceProj

section SmoothLocusAndIncidence

private lemma exists_units_smul_eq_mk_rep (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] (F : V) (hF : F ≠ 0) : ∃ c : Kˣ, c • F = (Projectivization.mk K F hF).rep :=
  (Projectivization.mk_eq_mk_iff K (Projectivization.mk K F hF).rep F _ hF).mp
    (Projectivization.mk_rep _)

private lemma mk_rep_mem_fano_iff {K : Type*} [Field K] {n d : ℕ}
    (F : homogeneousSubmodule (Fin n) K d)
    (hF : F ≠ 0) (W : Submodule K (Fin n → K)) :
    (Projectivization.mk K F hF).rep ∈ Module.Grassmannian.fanoIncidenceSubspace d W ↔
      F ∈ Module.Grassmannian.fanoIncidenceSubspace d W := by
  obtain ⟨c, hrep⟩ := exists_units_smul_eq_mk_rep K F hF
  rw [← hrep]
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.smul_mem _ (c : K) h⟩
  have h' := Submodule.smul_mem _ (c⁻¹ : Kˣ).val h
  rwa [Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h'

/-- Scaling a polynomial by a nonzero scalar preserves smoothness in every degree `d`. -/
theorem isSmoothHypersurfaceForm_smul_iff {K : Type*} [Field K] {κ : Type*} {d : ℕ} {c : K}
    (hc : c ≠ 0) (f : MvPolynomial κ K) :
    IsSmoothHypersurfaceForm d (c • f) ↔ IsSmoothHypersurfaceForm d f := by
  have hhom : (c • f).IsHomogeneous d ↔ f.IsHomogeneous d := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [smul_eq_C_mul]; exact h.C_mul c⟩
    rw [show f = C c⁻¹ * (c • f) by
      rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]]
    exact h.C_mul c⁻¹
  have hpderiv (i : κ) : pderiv i (c • f) = c • pderiv i f := by
    rw [smul_eq_C_mul, pderiv_C_mul, smul_eq_C_mul]
  simp only [isSmoothHypersurfaceForm_iff, hhom]
  refine and_congr_right fun _ ↦ ⟨fun h v hv hfv ↦ ?_, fun h v hv hcfv ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h v hv (by rw [smul_eq_C_mul, map_mul, eval_C, hfv, mul_zero])
    rw [hpderiv, smul_eq_C_mul, map_mul, eval_C, mul_ne_zero_iff] at hi; exact ⟨i, hi.2⟩
  · obtain ⟨i, hi⟩ := h v hv (by
      rw [smul_eq_C_mul, map_mul, eval_C, mul_eq_zero] at hcfv; exact hcfv.resolve_left hc)
    exact ⟨i, by rw [hpderiv, smul_eq_C_mul, map_mul, eval_C]; exact mul_ne_zero hc hi⟩

/-- Parameter locus in `ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)` of smooth projective
hypersurfaces of degree `d`. -/
def smoothHypersurfaceFormLocus (K : Type*) [Field K] (N d : ℕ) :
    Set (ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)) :=
  { p | IsSmoothHypersurfaceForm d p.rep.1 }

/-- Definitional unfolding of `MvPolynomial.smoothHypersurfaceFormLocus`. -/
theorem smoothHypersurfaceFormLocus_def (K : Type*) [Field K] (N d : ℕ) :
    smoothHypersurfaceFormLocus K N d = { p | IsSmoothHypersurfaceForm d p.rep.1 } := by rfl

/-- Membership characterization for `MvPolynomial.smoothHypersurfaceFormLocus`. -/
@[simp, grind =]
theorem mem_smoothHypersurfaceFormLocus_iff {K : Type*} [Field K] {N d : ℕ}
    {p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)} :
    p ∈ smoothHypersurfaceFormLocus K N d ↔ IsSmoothHypersurfaceForm d p.rep.1 := by rfl

/-- Homogeneous-coordinate membership criterion for `MvPolynomial.smoothHypersurfaceFormLocus`,
independent of the nonzero scalar multiple chosen for `F`. -/
theorem mk_mem_smoothHypersurfaceFormLocus_iff {K : Type*} [Field K] {N d : ℕ}
    (F : homogeneousSubmodule (Fin (N + 1)) K d) (hF : F ≠ 0) :
    Projectivization.mk K F hF ∈ smoothHypersurfaceFormLocus K N d ↔
      IsSmoothHypersurfaceForm d F.1 := by
  rw [mem_smoothHypersurfaceFormLocus_iff]
  obtain ⟨c, hrep⟩ := exists_units_smul_eq_mk_rep K F hF
  rw [show (Projectivization.mk K F hF).rep.1 = (c : K) • F.1 from congrArg Subtype.val hrep.symm,
    isSmoothHypersurfaceForm_smul_iff c.ne_zero]

/-- Whenever `(d : K) ≠ 0`, `smoothHypersurfaceFormLocus K N d` is nonempty, witnessed by the
Fermat polynomial `fermatPoly d (N + 1)`. -/
theorem smoothHypersurfaceFormLocus_nonempty {K : Type*} [Field K] {N d : ℕ} (hd : (d : K) ≠ 0) :
    (smoothHypersurfaceFormLocus K N d).Nonempty := by
  let F : homogeneousSubmodule (Fin (N + 1)) K d :=
    ⟨fermatPoly d (N + 1), isHomogeneous_fermatPoly d (N + 1)⟩
  have hs : IsSmoothHypersurfaceForm d F.1 := isSmoothHypersurfaceForm_fermatPoly hd
  have hF : F ≠ 0 := fun h0 ↦ hs.ne_zero (congrArg Subtype.val h0)
  exact ⟨Projectivization.mk K F hF, (mk_mem_smoothHypersurfaceFormLocus_iff F hF).mpr hs⟩

/-- Incidence predicate asserting that `p` represents a smooth degree-`d` hypersurface in `ℙ^N_K`
containing two linear subspaces `W₁, W₂` of projective dimensions `k₁, k₂` meeting in projective
dimension `m`. -/
def twoLinearSubspacesPair (K : Type*) [Field K] (N d k₁ k₂ m : ℕ)
    (p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)) : Prop :=
  p ∈ smoothHypersurfaceFormLocus K N d ∧
    ∃ W₁ W₂ : Submodule K (Fin (N + 1) → K),
      Module.finrank K W₁ = k₁ + 1 ∧ Module.finrank K W₂ = k₂ + 1 ∧
        Module.finrank K ↥(W₁ ⊓ W₂) = m + 1 ∧
        p.rep ∈ Module.Grassmannian.fanoIncidenceSubspace d W₁ ⊓
          Module.Grassmannian.fanoIncidenceSubspace d W₂

/-- Definitional unfolding of `MvPolynomial.twoLinearSubspacesPair`. -/
theorem twoLinearSubspacesPair_def (K : Type*) [Field K] (N d k₁ k₂ m : ℕ)
    (p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)) :
    twoLinearSubspacesPair K N d k₁ k₂ m p =
      (p ∈ smoothHypersurfaceFormLocus K N d ∧
        ∃ W₁ W₂ : Submodule K (Fin (N + 1) → K),
          Module.finrank K W₁ = k₁ + 1 ∧ Module.finrank K W₂ = k₂ + 1 ∧
            Module.finrank K ↥(W₁ ⊓ W₂) = m + 1 ∧
            p.rep ∈ Module.Grassmannian.fanoIncidenceSubspace d W₁ ⊓
              Module.Grassmannian.fanoIncidenceSubspace d W₂) := by rfl

/-- Equivalence characterization for `MvPolynomial.twoLinearSubspacesPair`. -/
@[simp, grind =]
theorem twoLinearSubspacesPair_iff {K : Type*} [Field K] {N d k₁ k₂ m : ℕ}
    {p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)} :
    twoLinearSubspacesPair K N d k₁ k₂ m p ↔
      p ∈ smoothHypersurfaceFormLocus K N d ∧
        ∃ W₁ W₂ : Submodule K (Fin (N + 1) → K),
          Module.finrank K W₁ = k₁ + 1 ∧ Module.finrank K W₂ = k₂ + 1 ∧
            Module.finrank K ↥(W₁ ⊓ W₂) = m + 1 ∧
            p.rep ∈ Module.Grassmannian.fanoIncidenceSubspace d W₁ ⊓
              Module.Grassmannian.fanoIncidenceSubspace d W₂ := by exact Iff.rfl

/-- Homogeneous-coordinate characterization of `twoLinearSubspacesPair`, independent of the
nonzero representative `F`. -/
theorem mk_twoLinearSubspacesPair_iff {K : Type*} [Field K] {N d k₁ k₂ m : ℕ}
    (F : homogeneousSubmodule (Fin (N + 1)) K d) (hF : F ≠ 0) :
    twoLinearSubspacesPair K N d k₁ k₂ m (Projectivization.mk K F hF) ↔
      IsSmoothHypersurfaceForm d F.1 ∧
        ∃ W₁ W₂ : Submodule K (Fin (N + 1) → K),
          Module.finrank K W₁ = k₁ + 1 ∧ Module.finrank K W₂ = k₂ + 1 ∧
            Module.finrank K ↥(W₁ ⊓ W₂) = m + 1 ∧
            F ∈ Module.Grassmannian.fanoIncidenceSubspace d W₁ ⊓
              Module.Grassmannian.fanoIncidenceSubspace d W₂ := by
  simp only [twoLinearSubspacesPair_iff, mk_mem_smoothHypersurfaceFormLocus_iff,
    Submodule.mem_inf, mk_rep_mem_fano_iff F hF]

/-- The incidence locus of smooth degree-`d` hypersurfaces in `ℙ^N_K` containing two subspaces of
dimensions `k₁, k₂` meeting in dimension `m`. -/
def twoLinearSubspacesPairLocus (K : Type*) [Field K] (N d k₁ k₂ m : ℕ) :
    Set (ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)) :=
  { p | twoLinearSubspacesPair K N d k₁ k₂ m p }

/-- Definitional unfolding of `MvPolynomial.twoLinearSubspacesPairLocus`. -/
theorem twoLinearSubspacesPairLocus_def (K : Type*) [Field K] (N d k₁ k₂ m : ℕ) :
    twoLinearSubspacesPairLocus K N d k₁ k₂ m =
      { p | twoLinearSubspacesPair K N d k₁ k₂ m p } := by rfl

/-- Membership characterization for `MvPolynomial.twoLinearSubspacesPairLocus`. -/
@[simp, grind =]
theorem mem_twoLinearSubspacesPairLocus_iff {K : Type*} [Field K] {N d k₁ k₂ m : ℕ}
    {p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)} :
    p ∈ twoLinearSubspacesPairLocus K N d k₁ k₂ m ↔
      twoLinearSubspacesPair K N d k₁ k₂ m p := by exact Iff.rfl

/-- Every point of `twoLinearSubspacesPairLocus K N d k₁ k₂ m` lies in
`smoothHypersurfaceFormLocus K N d`. -/
theorem twoLinearSubspacesPairLocus_subset_smooth (K : Type*) [Field K] (N d k₁ k₂ m : ℕ) :
    twoLinearSubspacesPairLocus K N d k₁ k₂ m ⊆ smoothHypersurfaceFormLocus K N d := by
  intro _ hp; exact hp.1

end SmoothLocusAndIncidence

section CompleteIntersectionIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Exact Hilbert function identity in degree `d ≥ e₁ + e₂` for a two-step homogeneous weakly
regular sequence `[g₁, g₂]` in `K[X₀, ..., X_N]`. -/
theorem hilbertFun_twoStep_completeIntersection {K : Type*} [Field K] {N d e₁ e₂ : ℕ}
    {g₁ g₂ : MvPolynomial (Fin (N + 1)) K}
    (hg₁ : g₁.IsHomogeneous e₁) (hg₂ : g₂.IsHomogeneous e₂)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) [g₁, g₂])
    (hd : e₁ + e₂ ≤ d) :
    (hilbertFun K N (Ideal.span {g₁, g₂}) d : ℤ) =
      ((d + N).choose N : ℤ) - ((d - e₁ + N).choose N : ℤ) -
        ((d - e₂ + N).choose N : ℤ) + ((d - (e₁ + e₂) + N).choose N : ℤ) := by
  have hhom₁ : (Ideal.span {g₁} : Ideal (MvPolynomial (Fin (N + 1)) K)).IsHomogeneous
      (homogeneousSubmodule (Fin (N + 1)) K) :=
    Ideal.homogeneous_span _ _ fun _ hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; exact ⟨e₁, (mem_homogeneousSubmodule e₁ g₁).mpr hg₁⟩
  have hbot_hom : (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)).IsHomogeneous
      (homogeneousSubmodule (Fin (N + 1)) K) := Ideal.IsHomogeneous.bot _
  have hreg₁ : IsSMulRegular
      (MvPolynomial (Fin (N + 1)) K ⧸ (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K))) g₁ := by
    have h0 := hreg.regular_mod_prev 0 (by simp)
    rw [List.take_zero, Ideal.smul_eq_mul, Ideal.ofList_nil, Ideal.bot_mul] at h0
    exact h0
  have hreg₂ : IsSMulRegular (MvPolynomial (Fin (N + 1)) K ⧸ Ideal.span {g₁}) g₂ := by
    have h1 := hreg.regular_mod_prev 1 (by simp)
    have heq : Ideal.ofList ([g₁, g₂].take 1) •
        (⊤ : Ideal (MvPolynomial (Fin (N + 1)) K)) = Ideal.span {g₁} := by
      rw [List.take_succ_cons, List.take_zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList]
      ext x; simp
    rw [heq] at h1; exact h1
  have hI₂ : Ideal.span {g₁, g₂} = Ideal.span {g₁} ⊔ Ideal.span {g₂} := by
    rw [← Ideal.span_union, Set.union_singleton, Set.pair_comm]
  have hbot_fun (m : ℕ) :
      hilbertFun K N (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) m = (m + N).choose N := by
    rw [hilbertFun_eq_finrank_quotientPiece]
    let q := TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (N + 1)) K)
      (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) m
    let φ : homogeneousSubmodule (Fin (N + 1)) K m →ₗ[K] q :=
      ((Ideal.Quotient.mkₐ K (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K))).toLinearMap.comp
        (homogeneousSubmodule (Fin (N + 1)) K m).subtype).codRestrict q fun p ↦
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ p.2
    have hbij : Function.Bijective φ := ⟨fun p₁ p₂ h ↦ Subtype.ext <| by
        have hv :
            Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) p₁.1 =
              Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) p₂.1 :=
          congrArg Subtype.val h
        rwa [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot,
          sub_eq_zero] at hv,
      fun ⟨_, hy⟩ ↦ let ⟨p, hp, hpy⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
        ⟨⟨p, hp⟩, Subtype.ext hpy⟩⟩
    rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq,
      Module.Grassmannian.finrank_homogeneousSubmodule_fin_succ]
  have step₁ (m : ℕ) (hm : e₁ ≤ m) :
      hilbertFun K N (Ideal.span {g₁}) m + (m - e₁ + N).choose N = (m + N).choose N := by
    have h := hilbertFun_sup_span_singleton_add hbot_hom hg₁ hreg₁ (m - e₁)
    rwa [bot_sup_eq, Nat.sub_add_cancel hm, hbot_fun, hbot_fun] at h
  have step₂ := hilbertFun_sup_span_singleton_add hhom₁ hg₂ hreg₂ (d - e₂)
  rw [Nat.sub_add_cancel (by omega : e₂ ≤ d), ← hI₂] at step₂
  have hs1 := step₁ d (by omega); have hs2 := step₁ (d - e₂) (by omega)
  rw [show d - e₂ - e₁ = d - (e₁ + e₂) by omega] at hs2; omega

/-- For any homogeneous weakly regular cubic pair `[g₁, g₂]` in `K[X₀, X₁, X₂, X₃]`, the Hilbert
function of `(g₁, g₂)` in degree `8` equals `63`. -/
theorem finrank_quotient_idealSpanTwo_octic {K : Type*} [Field K] {g₁ g₂ : MvPolynomial (Fin 4) K}
    (hg₁ : g₁.IsHomogeneous 3) (hg₂ : g₂.IsHomogeneous 3)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 4) K) [g₁, g₂]) :
    hilbertFun K 3 (Ideal.span {g₁, g₂}) 8 = 63 := by
  have h := hilbertFun_twoStep_completeIntersection hg₁ hg₂ hreg (by omega : 3 + 3 ≤ 8)
  have hc : (8 + 3 : ℕ).choose 3 = 165 ∧ (8 - 3 + 3 : ℕ).choose 3 = 56 ∧
      (8 - (3 + 3) + 3 : ℕ).choose 3 = 10 := by decide
  omega

/-- Incidence predicate asserting that `p` represents a smooth degree-`d` hypersurface in `ℙ^N_K`
containing both a complete-intersection curve `V(g₁, g₂)` of degrees `(e₁, e₂)` and a disjoint
line `ℙ(W)`. -/
def completeIntersectionCurveLinePair (K : Type*) [Field K] (N d e₁ e₂ : ℕ)
    (p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)) : Prop :=
  p ∈ smoothHypersurfaceFormLocus K N d ∧
    ∃ (g₁ g₂ : MvPolynomial (Fin (N + 1)) K) (W : Submodule K (Fin (N + 1) → K)),
      g₁.IsHomogeneous e₁ ∧ g₂.IsHomogeneous e₂ ∧
        RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) [g₁, g₂] ∧
        p.rep.1 ∈ Ideal.span {g₁, g₂} ∧ Module.finrank K W = 2 ∧
        p.rep ∈ Module.Grassmannian.fanoIncidenceSubspace d W ∧
        ∀ v ∈ W, v ≠ 0 → eval v g₁ ≠ 0 ∨ eval v g₂ ≠ 0

/-- Definitional unfolding of `MvPolynomial.completeIntersectionCurveLinePair`. -/
theorem completeIntersectionCurveLinePair_def (K : Type*) [Field K] (N d e₁ e₂ : ℕ)
    (p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)) :
    completeIntersectionCurveLinePair K N d e₁ e₂ p =
      (p ∈ smoothHypersurfaceFormLocus K N d ∧
        ∃ (g₁ g₂ : MvPolynomial (Fin (N + 1)) K) (W : Submodule K (Fin (N + 1) → K)),
          g₁.IsHomogeneous e₁ ∧ g₂.IsHomogeneous e₂ ∧
            RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) [g₁, g₂] ∧
            p.rep.1 ∈ Ideal.span {g₁, g₂} ∧ Module.finrank K W = 2 ∧
            p.rep ∈ Module.Grassmannian.fanoIncidenceSubspace d W ∧
            ∀ v ∈ W, v ≠ 0 → eval v g₁ ≠ 0 ∨ eval v g₂ ≠ 0) := by rfl

/-- Equivalence characterization for `MvPolynomial.completeIntersectionCurveLinePair`. -/
@[simp, grind =]
theorem completeIntersectionCurveLinePair_iff {K : Type*} [Field K] {N d e₁ e₂ : ℕ}
    {p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)} :
    completeIntersectionCurveLinePair K N d e₁ e₂ p ↔
      p ∈ smoothHypersurfaceFormLocus K N d ∧
        ∃ (g₁ g₂ : MvPolynomial (Fin (N + 1)) K) (W : Submodule K (Fin (N + 1) → K)),
          g₁.IsHomogeneous e₁ ∧ g₂.IsHomogeneous e₂ ∧
            RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) [g₁, g₂] ∧
            p.rep.1 ∈ Ideal.span {g₁, g₂} ∧ Module.finrank K W = 2 ∧
            p.rep ∈ Module.Grassmannian.fanoIncidenceSubspace d W ∧
            ∀ v ∈ W, v ≠ 0 → eval v g₁ ≠ 0 ∨ eval v g₂ ≠ 0 := by exact Iff.rfl

/-- Homogeneous-coordinate characterization of `completeIntersectionCurveLinePair`, independent
of the nonzero scalar multiple chosen for `F`. -/
theorem mk_completeIntersectionCurveLinePair_iff {K : Type*} [Field K] {N d e₁ e₂ : ℕ}
    (F : homogeneousSubmodule (Fin (N + 1)) K d) (hF : F ≠ 0) :
    completeIntersectionCurveLinePair K N d e₁ e₂ (Projectivization.mk K F hF) ↔
      IsSmoothHypersurfaceForm d F.1 ∧
        ∃ (g₁ g₂ : MvPolynomial (Fin (N + 1)) K) (W : Submodule K (Fin (N + 1) → K)),
          g₁.IsHomogeneous e₁ ∧ g₂.IsHomogeneous e₂ ∧
            RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin (N + 1)) K) [g₁, g₂] ∧
            F.1 ∈ Ideal.span {g₁, g₂} ∧ Module.finrank K W = 2 ∧
            F ∈ Module.Grassmannian.fanoIncidenceSubspace d W ∧
            ∀ v ∈ W, v ≠ 0 → eval v g₁ ≠ 0 ∨ eval v g₂ ≠ 0 := by
  obtain ⟨c, hrep⟩ := exists_units_smul_eq_mk_rep K F hF
  have hideal (g₁ g₂ : MvPolynomial (Fin (N + 1)) K) :
      (Projectivization.mk K F hF).rep.1 ∈ Ideal.span {g₁, g₂} ↔ F.1 ∈ Ideal.span {g₁, g₂} := by
    have heq : (Projectivization.mk K F hF).rep.1 = (c : K) • F.1 :=
      congrArg Subtype.val hrep.symm
    rw [heq, smul_eq_C_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ (Ideal.span {g₁, g₂}).mul_mem_left (C (c : K)) h⟩
    have h' := (Ideal.span {g₁, g₂}).mul_mem_left (C (c⁻¹ : Kˣ).val) h
    rwa [← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1, one_mul] at h'
  simp only [completeIntersectionCurveLinePair_iff, mk_mem_smoothHypersurfaceFormLocus_iff,
    hideal, mk_rep_mem_fano_iff F hF]

/-- Parameter locus in `ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)` of smooth degree-`d`
hypersurfaces containing a complete intersection of degrees `(e₁, e₂)` and a disjoint line. -/
def completeIntersectionCurveLinePairLocus (K : Type*) [Field K] (N d e₁ e₂ : ℕ) :
    Set (ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)) :=
  { p | completeIntersectionCurveLinePair K N d e₁ e₂ p }

/-- Definitional unfolding of `MvPolynomial.completeIntersectionCurveLinePairLocus`. -/
theorem completeIntersectionCurveLinePairLocus_def (K : Type*) [Field K] (N d e₁ e₂ : ℕ) :
    completeIntersectionCurveLinePairLocus K N d e₁ e₂ =
      { p | completeIntersectionCurveLinePair K N d e₁ e₂ p } := by rfl

/-- Membership characterization for `MvPolynomial.completeIntersectionCurveLinePairLocus`. -/
@[simp, grind =]
theorem mem_completeIntersectionCurveLinePairLocus_iff {K : Type*} [Field K] {N d e₁ e₂ : ℕ}
    {p : ℙ K (homogeneousSubmodule (Fin (N + 1)) K d)} :
    p ∈ completeIntersectionCurveLinePairLocus K N d e₁ e₂ ↔
      completeIntersectionCurveLinePair K N d e₁ e₂ p := by exact Iff.rfl

/-- Expected codimension in `|O_{ℙ^N}(d)|` of the locus of degree-`d` hypersurfaces containing
a complete intersection of degrees `(e₁, e₂)` and a disjoint line. -/
def expectedCompleteIntersectionCurveLineCodim (N d e₁ e₂ : ℕ) : ℕ :=
  let a := min e₁ e₂
  let b := max e₁ e₂
  let conds :=
    ((d + N).choose N -
      ((d - a + N).choose N + (d - b + N).choose N - (d - (a + b) + N).choose N)) + (d + 1)
  let params :=
    if a = b then 2 * ((a + N).choose N - 2) + 2 * (N - 1)
    else ((a + N).choose N - 1) + ((b + N).choose N - (b - a + N).choose N - 1) + 2 * (N - 1)
  conds - params

/-- Definitional unfolding of `MvPolynomial.expectedCompleteIntersectionCurveLineCodim`. -/
theorem expectedCompleteIntersectionCurveLineCodim_def (N d e₁ e₂ : ℕ) :
    expectedCompleteIntersectionCurveLineCodim N d e₁ e₂ =
      (((d + N).choose N -
        ((d - min e₁ e₂ + N).choose N + (d - max e₁ e₂ + N).choose N -
          (d - (min e₁ e₂ + max e₁ e₂) + N).choose N)) + (d + 1)) -
        (if min e₁ e₂ = max e₁ e₂ then 2 * ((min e₁ e₂ + N).choose N - 2) + 2 * (N - 1)
        else ((min e₁ e₂ + N).choose N - 1) +
          ((max e₁ e₂ + N).choose N - (max e₁ e₂ - min e₁ e₂ + N).choose N - 1) +
          2 * (N - 1)) := by rfl

/-- Expected codimension `32` (`(165 - (2 * 56 - 10) + 9) - (2 * (20 - 2) + 2 * 2)`) for smooth
octic surfaces in `ℙ³` containing a complete intersection of two cubics and a disjoint line. -/
@[simp]
theorem expectedCompleteIntersectionCurveLineCodim_octic_threefold :
    expectedCompleteIntersectionCurveLineCodim 3 8 3 3 = 32 := by decide

end CompleteIntersectionIncidence

section ComplexWitnesses

private noncomputable def cubicOmega : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

private lemma cubicOmega_pow_three : cubicOmega ^ 3 = 1 := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by
    calc (Real.sqrt 3 : ℂ) ^ 3 = (Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ) := by ring
      _ = 3 * (Real.sqrt 3 : ℂ) := by rw [hsq]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [cubicOmega]; ring_nf; rw [Complex.I_sq, hI3, hsq, h3]; ring

private lemma cubicOmega_ne_one : cubicOmega ≠ 1 := by
  intro h; have him := congrArg Complex.im h; simp [cubicOmega] at him

private noncomputable def pairVec {N : ℕ} (a : Fin N → ℂ) (j : Fin N) (i : Fin (2 * N)) : ℂ :=
  if i.1 = 2 * j.1 then 1 else if i.1 = 2 * j.1 + 1 then a j else 0

private lemma pairVec_even_self {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    pairVec a j ⟨2 * j.1, by omega⟩ = 1 := by simp [pairVec]

private lemma pairVec_odd_self {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    pairVec a j ⟨2 * j.1 + 1, by omega⟩ = a j := by simp [pairVec]

private lemma pairVec_even_of_ne {N : ℕ} (a : Fin N → ℂ) {j j' : Fin N} (h : j' ≠ j) :
    pairVec a j' ⟨2 * j.1, by omega⟩ = 0 := by
  have h1 : (2 * j.1 : ℕ) ≠ 2 * j'.1 := fun h0 ↦ h (Fin.ext (by omega)).symm
  simp [pairVec, h1, show (2 * j.1 : ℕ) ≠ 2 * j'.1 + 1 by omega]

private lemma pairVec_odd_of_ne {N : ℕ} (a : Fin N → ℂ) {j j' : Fin N} (h : j' ≠ j) :
    pairVec a j' ⟨2 * j.1 + 1, by omega⟩ = 0 := by
  have h2 : (j.1 : ℕ) ≠ j'.1 := fun h0 ↦ h (Fin.ext h0).symm
  simp [pairVec, show (2 * j.1 + 1 : ℕ) ≠ 2 * j'.1 by omega, h2]

private lemma sum_pairVec_even {N : ℕ} (a c : Fin N → ℂ) (j : Fin N) :
    (∑ j' : Fin N, c j' • pairVec a j') ⟨2 * j.1, by omega⟩ = c j := by
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [pairVec_even_of_ne a hj'])
    (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
  simp [pairVec_even_self]

private lemma sum_pairVec_odd {N : ℕ} (a c : Fin N → ℂ) (j : Fin N) :
    (∑ j' : Fin N, c j' • pairVec a j') ⟨2 * j.1 + 1, by omega⟩ = a j * c j := by
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [pairVec_odd_of_ne a hj'])
    (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
  rw [Pi.smul_apply, smul_eq_mul, pairVec_odd_self, mul_comm]

private lemma finrank_pairSpan {N : ℕ} (a : Fin N → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (pairVec a))) = N := by
  have hli : LinearIndependent ℂ (pairVec a) := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h := congrFun hc ⟨2 * j.1, by omega⟩; rw [sum_pairVec_even] at h; exact h
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma fermatCubic_pair_zero {N : ℕ} (v : Fin (2 * N) → ℂ)
    (hv : ∀ j : Fin N, v ⟨2 * j.1, by omega⟩ + v ⟨2 * j.1 + 1, by omega⟩ = 0 ∨
      cubicOmega * v ⟨2 * j.1, by omega⟩ + v ⟨2 * j.1 + 1, by omega⟩ = 0) :
    eval v (fermatPoly 3 (2 * N)) = 0 := by
  rw [eval_fermatPoly]
  let e : Fin N × Fin 2 ≃ Fin (2 * N) :=
    { toFun := fun ⟨j, k⟩ ↦ ⟨2 * j.1 + k.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨_, k⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun i ↦ by ext; simp; omega }
  have hsum : ∑ i : Fin (2 * N), v i ^ 3 =
      ∑ j : Fin N, (v ⟨2 * j.1, by omega⟩ ^ 3 + v ⟨2 * j.1 + 1, by omega⟩ ^ 3) := by
    rw [← (Fintype.sum_equiv e (fun p ↦ v (e p) ^ 3) (fun i ↦ v i ^ 3) fun _ ↦ rfl),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_two]; rfl
  rw [hsum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hv j with h1 | h2
  · rw [eq_neg_of_add_eq_zero_right h1]; ring
  · rw [eq_neg_of_add_eq_zero_right h2]
    calc v ⟨2 * j.1, by omega⟩ ^ 3 + (-(cubicOmega * v ⟨2 * j.1, by omega⟩)) ^ 3
      _ = (1 - cubicOmega ^ 3) * v ⟨2 * j.1, by omega⟩ ^ 3 := by ring
      _ = 0 := by rw [cubicOmega_pow_three, sub_self, zero_mul]

private lemma mem_fano_fermatCubic_pairSpan {N : ℕ} (a : Fin (N + 1) → ℂ)
    (ha : ∀ j, a j = -1 ∨ a j = -cubicOmega) :
    (⟨fermatPoly 3 (2 * (N + 1)), isHomogeneous_fermatPoly 3 _⟩ :
        homogeneousSubmodule (Fin (2 * (N + 1))) ℂ 3) ∈
      Module.Grassmannian.fanoIncidenceSubspace 3 (Submodule.span ℂ (Set.range (pairVec a))) :=
  mem_fanoIncidenceSubspace_of_eval_span_zero fun v hv ↦ by
    rw [Submodule.mem_span_range_iff_exists_fun] at hv; obtain ⟨c, rfl⟩ := hv
    refine fermatCubic_pair_zero _ fun j ↦ ?_
    rw [sum_pairVec_even, sum_pairVec_odd]
    rcases ha j with h | h <;> [left; right] <;> rw [h] <;> ring

private lemma fermatCubic_pair_witness_aux {N k : ℕ} (hk : k ≤ N + 1) :
    let a₁ : Fin (N + 1) → ℂ := fun _ ↦ -1
    let a₂ : Fin (N + 1) → ℂ := fun j ↦ if j.1 < k then -1 else -cubicOmega
    let W₁ := Submodule.span ℂ (Set.range (pairVec a₁))
    let W₂ := Submodule.span ℂ (Set.range (pairVec a₂))
    Module.finrank ℂ ↥(W₁ ⊓ W₂) = k := by
  intro a₁ a₂ W₁ W₂
  let u : Fin k → Fin (2 * (N + 1)) → ℂ := fun i ↦ pairVec a₁ ⟨i.1, by omega⟩
  have hinf_eq : W₁ ⊓ W₂ = Submodule.span ℂ (Set.range u) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro v ⟨hv₁, hv₂⟩
      change v ∈ Submodule.span ℂ (Set.range (pairVec a₁)) at hv₁
      change v ∈ Submodule.span ℂ (Set.range (pairVec a₂)) at hv₂
      rw [Submodule.mem_span_range_iff_exists_fun] at hv₁ hv₂
      obtain ⟨c₁, rfl⟩ := hv₁; obtain ⟨c₂, hc₂⟩ := hv₂
      have heven (j : Fin (N + 1)) : c₁ j = c₂ j := by
        have h := congrFun hc₂ ⟨2 * j.1, by omega⟩
        rwa [sum_pairVec_even, sum_pairVec_even, eq_comm] at h
      have hodd (j : Fin (N + 1)) (hj : k ≤ j.1) : c₁ j = 0 := by
        have h := congrFun hc₂ ⟨2 * j.1 + 1, by omega⟩
        rw [sum_pairVec_odd, sum_pairVec_odd, ← heven j] at h
        have hnot : ¬ j.1 < k := by omega
        have hmul : (cubicOmega - 1) * c₁ j = 0 := by
          simp only [a₁, a₂, hnot, ↓reduceIte] at h; linear_combination -h
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr cubicOmega_ne_one)
      have hsum : ∑ j : Fin (N + 1), c₁ j • pairVec a₁ j =
          ∑ i : Fin k, c₁ ⟨i.1, by omega⟩ • u i := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun i : Fin k ↦
            (⟨i.1, by omega⟩ : Fin (N + 1))) Finset.univ)) fun j _ hj ↦ ?_]
        · exact Finset.sum_image fun i _ i' _ hi ↦ Fin.ext (congrArg (@Fin.val (N + 1)) hi)
        · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
          rw [hodd j (by by_contra hlt; exact hj ⟨j.1, by omega⟩ (Fin.ext rfl)), zero_smul]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      refine ⟨Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩, ?_⟩
      rw [show u i = pairVec a₂ ⟨i.1, by omega⟩ by
        ext q; simp only [u, pairVec, a₁, a₂, i.2, ↓reduceIte]]
      exact Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩
  have hli : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h := congrFun hc ⟨2 * i.1, by omega⟩
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun i' _ hi' ↦ by
        have hne : (⟨i'.1, by omega⟩ : Fin (N + 1)) ≠ ⟨i.1, by omega⟩ :=
          fun h0 ↦ hi' (Fin.ext (congrArg (@Fin.val (N + 1)) h0))
        rw [Pi.smul_apply, show u i' = pairVec a₁ ⟨i'.1, by omega⟩ from rfl,
          pairVec_even_of_ne a₁ hne, smul_zero])
      (fun hm ↦ (hm (Finset.mem_univ i)).elim)] at h
    simpa [u, pairVec_even_self] using h
  rw [hinf_eq, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Cubic sixfold (`ℙ⁷_ℂ`) witness**: there exists a smooth cubic sixfold containing two
`3`-planes meeting in a single point (`k₁ = k₂ = 3, m = 0`). -/
theorem exists_twoLinearSubspacesPair_cubic_sixfold :
    ∃ p : ℙ ℂ (homogeneousSubmodule (Fin 8) ℂ 3),
      twoLinearSubspacesPair ℂ 7 3 3 3 0 p := by
  let F : homogeneousSubmodule (Fin 8) ℂ 3 := ⟨fermatPoly 3 8, isHomogeneous_fermatPoly 3 8⟩
  have hs : IsSmoothHypersurfaceForm 3 F.1 := isSmoothHypersurfaceForm_fermatPoly (by norm_num)
  have hF : F ≠ 0 := fun h0 ↦ hs.ne_zero (congrArg Subtype.val h0)
  let a₁ : Fin 4 → ℂ := fun _ ↦ -1
  let a₂ : Fin 4 → ℂ := fun j ↦ if j.1 < 1 then -1 else -cubicOmega
  refine ⟨Projectivization.mk ℂ F hF, (mk_twoLinearSubspacesPair_iff F hF).mpr ⟨hs,
    Submodule.span ℂ (Set.range (pairVec a₁)), Submodule.span ℂ (Set.range (pairVec a₂)),
    finrank_pairSpan a₁, finrank_pairSpan a₂, fermatCubic_pair_witness_aux (N := 3) (by omega),
    mem_fano_fermatCubic_pairSpan a₁ (fun _ ↦ Or.inl rfl),
    mem_fano_fermatCubic_pairSpan a₂ (fun j ↦ by
      by_cases h : j.1 < 1
      · exact Or.inl (ite_eq_left_iff.mpr fun h0 ↦ absurd h h0)
      · exact Or.inr (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h))⟩⟩

/-- **Cubic eightfold (`ℙ⁹_ℂ`) witness**: there exists a smooth cubic eightfold containing two
`4`-planes meeting along a line (`k₁ = k₂ = 4, m = 1`). -/
theorem exists_twoLinearSubspacesPair_cubic_eightfold :
    ∃ p : ℙ ℂ (homogeneousSubmodule (Fin 10) ℂ 3),
      twoLinearSubspacesPair ℂ 9 3 4 4 1 p := by
  let F : homogeneousSubmodule (Fin 10) ℂ 3 := ⟨fermatPoly 3 10, isHomogeneous_fermatPoly 3 10⟩
  have hs : IsSmoothHypersurfaceForm 3 F.1 := isSmoothHypersurfaceForm_fermatPoly (by norm_num)
  have hF : F ≠ 0 := fun h0 ↦ hs.ne_zero (congrArg Subtype.val h0)
  let a₁ : Fin 5 → ℂ := fun _ ↦ -1
  let a₂ : Fin 5 → ℂ := fun j ↦ if j.1 < 2 then -1 else -cubicOmega
  refine ⟨Projectivization.mk ℂ F hF, (mk_twoLinearSubspacesPair_iff F hF).mpr ⟨hs,
    Submodule.span ℂ (Set.range (pairVec a₁)), Submodule.span ℂ (Set.range (pairVec a₂)),
    finrank_pairSpan a₁, finrank_pairSpan a₂, fermatCubic_pair_witness_aux (N := 4) (by omega),
    mem_fano_fermatCubic_pairSpan a₁ (fun _ ↦ Or.inl rfl),
    mem_fano_fermatCubic_pairSpan a₂ (fun j ↦ by
      by_cases h : j.1 < 2
      · exact Or.inl (ite_eq_left_iff.mpr fun h0 ↦ absurd h h0)
      · exact Or.inr (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h))⟩⟩

private noncomputable def eta16 : ℂ := Complex.exp (Real.pi * Complex.I / 8)

private lemma eta16_pow_eight : eta16 ^ 8 = -1 := by
  rw [eta16, ← Complex.exp_nat_mul]
  rw [show ((8 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I / 8) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]

private lemma eta16_pow_odd_pow_eight {k : ℕ} (hk : Odd k) : (eta16 ^ k) ^ 8 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, eta16_pow_eight, hk.neg_one_pow]

private lemma eta16_pow_ne {j k : ℕ} (hjk : j < k) (hk : k - j < 16) : eta16 ^ j ≠ eta16 ^ k := by
  intro heq
  have hne : eta16 ^ j ≠ 0 := pow_ne_zero _ (by rw [eta16]; exact Complex.exp_ne_zero _)
  have hpow : eta16 ^ (k - j) = 1 :=
    mul_left_cancel₀ hne (by rw [← pow_add, Nat.add_sub_cancel' hjk.le, heq, mul_one])
  rw [eta16, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hpow
  obtain ⟨m, hm⟩ := hpow
  have h1 : ((k - j : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I / 8) =
      (((k - j : ℕ) : ℝ) * Real.pi / 8 : ℝ) * Complex.I := by push_cast; ring
  have h2 : (m : ℂ) * (2 * Real.pi * Complex.I) =
      ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2] at hm
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have hdiv : ((k - j : ℕ) : ℝ) / 8 = 2 * (m : ℝ) :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hZ : ((k - j : ℕ) : ℤ) = 16 * m := by
    exact_mod_cast (by linarith : ((k - j : ℕ) : ℝ) = 16 * m)
  omega

private lemma exists_factor_pow_eight_add {R : Type*} [CommRing R] [Algebra ℂ R] (u v : R) :
    ∃ Q : R, u ^ 8 + v ^ 8 =
      ((u - algebraMap ℂ R (eta16 ^ 1) * v) * (u - algebraMap ℂ R (eta16 ^ 3) * v) *
        (u - algebraMap ℂ R (eta16 ^ 5) * v)) * Q := by
  let η : R := algebraMap ℂ R eta16
  have h8 : η ^ 8 = -1 := by rw [← map_pow, eta16_pow_eight, map_neg, map_one]
  have h10 : η ^ 10 = -η ^ 2 := by rw [show (10 : ℕ) = 8 + 2 by decide, pow_add, h8]; ring
  have h12 : η ^ 12 = -η ^ 4 := by rw [show (12 : ℕ) = 8 + 4 by decide, pow_add, h8]; ring
  refine ⟨(u + η * v) * (u + η ^ 5 * v) * (u + η ^ 3 * v) * (u ^ 2 + η ^ 6 * v ^ 2), ?_⟩
  rw [show algebraMap ℂ R (eta16 ^ 1) = η by rw [pow_one],
    map_pow (algebraMap ℂ R) eta16 3, map_pow (algebraMap ℂ R) eta16 5]
  have a1 : u ^ 4 - η ^ 4 * v ^ 4 =
      (u - η * v) * (u + η * v) * ((u - η ^ 5 * v) * (u + η ^ 5 * v)) := by
    calc u ^ 4 - η ^ 4 * v ^ 4 = (u ^ 2 - η ^ 2 * v ^ 2) * (u ^ 2 - η ^ 10 * v ^ 2) := by
          rw [h10]; ring
      _ = _ := by ring
  have a2 : u ^ 4 + η ^ 4 * v ^ 4 =
      (u - η ^ 3 * v) * (u + η ^ 3 * v) * (u ^ 2 + η ^ 6 * v ^ 2) := by
    calc u ^ 4 + η ^ 4 * v ^ 4 = u ^ 4 - η ^ 12 * v ^ 4 := by rw [h12]; ring
      _ = _ := by ring
  calc u ^ 8 + v ^ 8 = u ^ 8 - η ^ 8 * v ^ 8 := by rw [h8]; ring
    _ = (u ^ 4 - η ^ 4 * v ^ 4) * (u ^ 4 + η ^ 4 * v ^ 4) := by ring
    _ = _ := by rw [a1, a2]; ring

private lemma isWeaklyRegular_two_split_cubic :
    let g₁ : MvPolynomial (Fin 4) ℂ :=
      (X 0 - C (eta16 ^ 1) * X 1) * (X 0 - C (eta16 ^ 3) * X 1) * (X 0 - C (eta16 ^ 5) * X 1)
    let g₂ : MvPolynomial (Fin 4) ℂ :=
      (X 2 - C (eta16 ^ 1) * X 3) * (X 2 - C (eta16 ^ 3) * X 3) * (X 2 - C (eta16 ^ 5) * X 3)
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 4) ℂ) [g₁, g₂] := by
  intro g₁ g₂
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine ⟨fun a b hab ↦ mul_left_cancel₀ (fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0, 0]) h0; simp [g₁] at h) hab, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  let e : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
    (renameEquiv ℂ (Equiv.swap (0 : Fin 4) 2)).trans (finSuccEquiv ℂ 3)
  let g₁' : MvPolynomial (Fin 3) ℂ :=
    (X 1 - C (eta16 ^ 1) * X 0) * (X 1 - C (eta16 ^ 3) * X 0) * (X 1 - C (eta16 ^ 5) * X 0)
  let g₂' : Polynomial (MvPolynomial (Fin 3) ℂ) :=
    (Polynomial.X - Polynomial.C (C (eta16 ^ 1) * X 2)) *
      (Polynomial.X - Polynomial.C (C (eta16 ^ 3) * X 2)) *
      (Polynomial.X - Polynomial.C (C (eta16 ^ 5) * X 2))
  have heC (a : ℂ) : e (C a) = Polynomial.C (C a) := by
    rw [← MvPolynomial.algebraMap_eq, e.commutes,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 3) ℂ),
      Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have he_g₁ : e g₁ = Polynomial.C g₁' := by
    have h0 : e (X 0) = Polynomial.C (X 1) := by
      rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
        show (Equiv.swap (0 : Fin 4) 2) 0 = Fin.succ 1 by decide, finSuccEquiv_X_succ]
    have h1 : e (X 1) = Polynomial.C (X 0) := by
      rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
        show (Equiv.swap (0 : Fin 4) 2) 1 = Fin.succ 0 by decide, finSuccEquiv_X_succ]
    simp only [g₁, g₁', map_mul, map_sub, map_pow, heC, h0, h1]
  have he_g₂ : e g₂ = g₂' := by
    have h2 : e (X 2) = Polynomial.X := by
      rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
        show (Equiv.swap (0 : Fin 4) 2) 2 = 0 by decide, finSuccEquiv_X_zero]
    have h3 : e (X 3) = Polynomial.C (X 2) := by
      rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
        show (Equiv.swap (0 : Fin 4) 2) 3 = Fin.succ 2 by decide, finSuccEquiv_X_succ]
    simp only [g₂, g₂', map_mul, map_sub, map_pow, heC, h2, h3]
  have hg₂_monic : g₂'.Monic :=
    ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul
      (Polynomial.monic_X_sub_C _)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton] at hf ⊢
  obtain ⟨q, hq⟩ := hf
  have hq_e : e g₂ * e f = e g₁ * e q := by simpa [smul_eq_mul] using congrArg e hq
  rw [he_g₁, he_g₂] at hq_e
  let π := Ideal.Quotient.mk (Ideal.span {g₁'})
  have hπ := congrArg (Polynomial.mapRingHom π) hq_e
  have hπ_g₁ : (Polynomial.mapRingHom π) (Polynomial.C g₁') = 0 := by
    change Polynomial.map π (Polynomial.C g₁') = 0
    rw [Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
      Polynomial.C_0]
  rw [map_mul (Polynomial.mapRingHom π) g₂' (e f),
    map_mul (Polynomial.mapRingHom π) (Polynomial.C g₁') (e q), hπ_g₁, zero_mul] at hπ
  have hmonic : ((Polynomial.mapRingHom π) g₂').Monic := hg₂_monic.map π
  have hπf : (Polynomial.mapRingHom π) (e f) = 0 := by
    by_contra hne
    have hm : ((Polynomial.mapRingHom π) g₂').leadingCoeff *
        ((Polynomial.mapRingHom π) (e f)).leadingCoeff ≠ 0 := by
      rw [hmonic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
    have h0 := (Polynomial.leadingCoeff_mul' hm).symm
    rw [hπ, Polynomial.leadingCoeff_zero] at h0; exact absurd h0 hm
  have hcoeff : ∀ k : ℕ, g₁' ∣ (e f).coeff k := fun k ↦ by
    have hk := congrArg (fun p : Polynomial (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {g₁'}) ↦
      p.coeff k) hπf
    change (Polynomial.map π (e f)).coeff k = 0 at hk
    rwa [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hk
  choose c hc using hcoeff
  let Q : Polynomial (MvPolynomial (Fin 3) ℂ) :=
    ∑ k ∈ (e f).support, Polynomial.C (c k) * Polynomial.X ^ k
  have he_f : e f = Polynomial.C g₁' * Q := by
    rw [Polynomial.as_sum_support_C_mul_X_pow (e f), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hc k, Polynomial.C_mul]; ring
  refine ⟨e.symm Q, e.injective ?_⟩
  rw [map_mul, AlgEquiv.apply_symm_apply, he_g₁, he_f]

private lemma splitCubic_eval_ne_zero {z : ℂ} (hz : z ≠ 0) :
    (z * eta16 ^ 7 - eta16 ^ 1 * z) * (z * eta16 ^ 7 - eta16 ^ 3 * z) *
      (z * eta16 ^ 7 - eta16 ^ 5 * z) ≠ 0 := by
  have h1 : eta16 ^ 7 - eta16 ^ 1 ≠ 0 := sub_ne_zero.mpr (eta16_pow_ne (by decide) (by decide)).symm
  have h3 : eta16 ^ 7 - eta16 ^ 3 ≠ 0 := sub_ne_zero.mpr (eta16_pow_ne (by decide) (by decide)).symm
  have h5 : eta16 ^ 7 - eta16 ^ 5 ≠ 0 := sub_ne_zero.mpr (eta16_pow_ne (by decide) (by decide)).symm
  rw [show (z * eta16 ^ 7 - eta16 ^ 1 * z) * (z * eta16 ^ 7 - eta16 ^ 3 * z) *
      (z * eta16 ^ 7 - eta16 ^ 5 * z) = z ^ 3 * (eta16 ^ 7 - eta16 ^ 1) *
        (eta16 ^ 7 - eta16 ^ 3) * (eta16 ^ 7 - eta16 ^ 5) by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hz) h1) h3) h5

/-- **Octic surface (`ℙ³_ℂ`) witness**: there exists a smooth degree-`8` surface in `ℙ³_ℂ`
containing a complete intersection curve of type `(3, 3)` and a disjoint line. -/
theorem exists_completeIntersectionCurveLinePair_octic_threefold :
    ∃ p : ℙ ℂ (homogeneousSubmodule (Fin 4) ℂ 8),
      completeIntersectionCurveLinePair ℂ 3 8 3 3 p := by
  let F : homogeneousSubmodule (Fin 4) ℂ 8 := ⟨fermatPoly 8 4, isHomogeneous_fermatPoly 8 4⟩
  have hs : IsSmoothHypersurfaceForm 8 F.1 := isSmoothHypersurfaceForm_fermatPoly (by norm_num)
  have hF : F ≠ 0 := fun h0 ↦ hs.ne_zero (congrArg Subtype.val h0)
  refine ⟨Projectivization.mk ℂ F hF, (mk_completeIntersectionCurveLinePair_iff F hF).mpr ⟨hs, ?_⟩⟩
  let g₁ : MvPolynomial (Fin 4) ℂ :=
    (X 0 - C (eta16 ^ 1) * X 1) * (X 0 - C (eta16 ^ 3) * X 1) * (X 0 - C (eta16 ^ 5) * X 1)
  let g₂ : MvPolynomial (Fin 4) ℂ :=
    (X 2 - C (eta16 ^ 1) * X 3) * (X 2 - C (eta16 ^ 3) * X 3) * (X 2 - C (eta16 ^ 5) * X 3)
  let u : Fin 2 → Fin 4 → ℂ := ![ ![eta16 ^ 7, 1, 0, 0], ![0, 0, eta16 ^ 7, 1] ]
  let W : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ (Set.range u)
  have hg₁ : g₁.IsHomogeneous 3 :=
    (((isHomogeneous_X ℂ 0).sub ((isHomogeneous_X ℂ 1).C_mul _)).mul
      ((isHomogeneous_X ℂ 0).sub ((isHomogeneous_X ℂ 1).C_mul _))).mul
      ((isHomogeneous_X ℂ 0).sub ((isHomogeneous_X ℂ 1).C_mul _))
  have hg₂ : g₂.IsHomogeneous 3 :=
    (((isHomogeneous_X ℂ 2).sub ((isHomogeneous_X ℂ 3).C_mul _)).mul
      ((isHomogeneous_X ℂ 2).sub ((isHomogeneous_X ℂ 3).C_mul _))).mul
      ((isHomogeneous_X ℂ 2).sub ((isHomogeneous_X ℂ 3).C_mul _))
  obtain ⟨Q₁, hQ₁⟩ := exists_factor_pow_eight_add (X 0 : MvPolynomial (Fin 4) ℂ) (X 1)
  obtain ⟨Q₂, hQ₂⟩ := exists_factor_pow_eight_add (X 2 : MvPolynomial (Fin 4) ℂ) (X 3)
  simp only [MvPolynomial.algebraMap_eq] at hQ₁ hQ₂
  have hF_mem : F.1 ∈ Ideal.span {g₁, g₂} := by
    have hsum : F.1 = (X 0 ^ 8 + X 1 ^ 8) + (X 2 ^ 8 + X 3 ^ 8) := by
      change fermatPoly 8 4 = _; rw [fermatPoly_def, Fin.sum_univ_four]; ring
    rw [hsum, hQ₁, hQ₂]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hW_dim : Module.finrank ℂ W = 2 := by
    have hli : LinearIndependent ℂ u := by
      rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      · simpa [u] using congrFun hc 1
      · simpa [u] using congrFun hc 3
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hF_W : F ∈ Module.Grassmannian.fanoIncidenceSubspace 8 W :=
    mem_fanoIncidenceSubspace_of_eval_span_zero fun v hv ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun] at hv; obtain ⟨c, rfl⟩ := hv
      change eval (∑ i : Fin 2, c i • u i) (fermatPoly 8 4) = 0
      rw [eval_fermatPoly, Fin.sum_univ_four]
      have hη : (eta16 ^ 7) ^ 8 = -1 := eta16_pow_odd_pow_eight (by decide : Odd 7)
      simp only [Fin.isValue, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul, Fin.sum_univ_two,
        Matrix.cons_val_one, mul_zero, add_zero, mul_one, Matrix.cons_val, zero_add, u]
      have h0 : (c 0 * eta16 ^ 7) ^ 8 + c 0 ^ 8 + (c 1 * eta16 ^ 7) ^ 8 + c 1 ^ 8 =
          (c 0 ^ 8 + c 1 ^ 8) * ((eta16 ^ 7) ^ 8 + 1) := by ring
      rw [h0, hη, neg_add_cancel, mul_zero]
  have hdisj : ∀ v ∈ W, v ≠ 0 → eval v g₁ ≠ 0 ∨ eval v g₂ ≠ 0 := by
    intro v hv hv0
    change v ∈ Submodule.span ℂ (Set.range u) at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv; obtain ⟨c, rfl⟩ := hv
    have hc : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hv0; ext i; simp [h0.1, h0.2, Fin.sum_univ_two]
    rcases hc with hc0 | hc1
    · left; simp only [g₁, map_mul, map_sub, eval_X, eval_C, Fin.sum_univ_two, u]
      simpa using splitCubic_eval_ne_zero hc0
    · right; simp only [g₂, map_mul, map_sub, eval_X, eval_C, Fin.sum_univ_two, u]
      simpa using splitCubic_eval_ne_zero hc1
  exact ⟨g₁, g₂, W, hg₁, hg₂, isWeaklyRegular_two_split_cubic, hF_mem, hW_dim, hF_W, hdisj⟩

end ComplexWitnesses

end MvPolynomial
