module

public import PaperLib.Analysis.OperatorAlgebras.CompactQuantumGroups.TemperleyLiebCategory
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.Order.Star.Basic

/-!
# Colored Jones–Wenzl Projections and Positive Trace

This module develops the lower-through ideal and colored Jones–Wenzl projections for the
involution-colored Temperley–Lieb category `PaperLib.CStarAlgebra.tlHomSpace` on
`EuclideanSpace ℂ (Fin k → Fin N)`, together with their non-vanishing and positive trace for
`N ≥ 2`.

## Main definitions

- `PaperLib.CStarAlgebra.tlLowSpan`: the two-sided lower-through ideal in `tlHomSpace N inv c c`.
- `PaperLib.CStarAlgebra.jwSub` and `PaperLib.CStarAlgebra.jwProj`: the colored Jones–Wenzl
  subspace and orthogonal projection.
- `PaperLib.CStarAlgebra.isoVec`: the isotropic witness vector in `jwSub` for `N ≥ 2`.

## Main results

- `PaperLib.CStarAlgebra.jwProj_mem_tlHomSpace`,
  `PaperLib.CStarAlgebra.capAdjCLM_comp_jwProj_eq_zero`,
  `PaperLib.CStarAlgebra.jwProj_comp_cupAdjCLM_eq_zero`, and
  `PaperLib.CStarAlgebra.mem_jwSub_of_forall_capAdjCLM_eq_zero`: algebraic characterization of
  the colored Jones–Wenzl projections.
- `PaperLib.CStarAlgebra.one_le_finrank_jwSub`, `PaperLib.CStarAlgebra.trace_jwProj_eq_finrank`,
  and `PaperLib.CStarAlgebra.trace_jwProj_ne_zero`: non-vanishing and positive trace for `N ≥ 2`.

## References

- V. F. R. Jones, *Index for subfactors*, Invent. Math. **72** (1983), 1–25.
- H. Wenzl, *On sequences of projections*, C. R. Math. Rep. Acad. Sci. Canada **9** (1987), 5–9.
- T. Banica, *Le groupe quantique compact libre $U(n)$*,
  Commun. Math. Phys. **190** (1997), 143–172.
- T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*,
  Adv. Math. **222** (2009), 1461–1501.
-/

public section

namespace PaperLib.CStarAlgebra

open scoped ComplexOrder InnerProductSpace

/-! ### Section 1: Unit of a Finite-Dimensional `*`-Subalgebra of `B(H)` -/

private theorem eq_zero_of_adjoint_comp_eq_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {S : H₁ →L[ℂ] H₂} (hS : S.adjoint.comp S = 0) : S = 0 := by
  ext x
  have h0 : ⟪S x, S x⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hS]
    simp
  exact inner_self_eq_zero.mp h0

private theorem starProjection_eq_self_of_idemp_adj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {e : H →L[ℂ] H} [(LinearMap.range e.toLinearMap).HasOrthogonalProjection]
    (hidem : e.comp e = e) (hadj : e.adjoint = e) :
    (LinearMap.range e.toLinearMap).starProjection = e := by
  set U := LinearMap.range e.toLinearMap
  ext x
  have h1 : e x ∈ U := ⟨x, rfl⟩
  have h2 : x - e x ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    change ⟪e z, x - e x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, map_sub,
      ← ContinuousLinearMap.comp_apply, hidem, sub_self, inner_zero_right]
  have hx : x = e x + (x - e x) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hx]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr h1,
    (Submodule.starProjection_apply_eq_zero_iff U).mpr h2, add_zero]

private theorem adjoint_starProjection_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    U.starProjection.adjoint = U.starProjection := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hx : x = U.starProjection x + (x - U.starProjection x) := (add_sub_cancel _ _).symm
  have hy : y = U.starProjection y + (y - U.starProjection y) := (add_sub_cancel _ _).symm
  have h1 : ⟪U.starProjection x, y - U.starProjection y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal y) _
      (Submodule.starProjection_apply_mem U x)
  have h2 : ⟪x - U.starProjection x, U.starProjection y⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have := (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
      (Submodule.starProjection_apply_mem U y)
    simp [this]
  conv_lhs => rw [hy, inner_add_right, h1, add_zero]
  conv_rhs => rw [hx, inner_add_left, h2, add_zero]

private theorem spectralProj_aux {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Submodule ℂ (H →L[ℂ] H))
    (hcomp : ∀ S ∈ J, ∀ T ∈ J, S.comp T ∈ J)
    {A e : H →L[ℂ] H} (hA : A ∈ J) (hAe : A.comp e = 0) (heA : e.comp A = 0)
    (L : List ℝ) :
    let P := (L.map fun (r : ℝ) ↦ ContinuousLinearMap.id ℂ H - (r : ℂ)⁻¹ • A).prod
    (ContinuousLinearMap.id ℂ H - P) ∈ J ∧
      (ContinuousLinearMap.id ℂ H - P).comp e = 0 ∧
      e.comp (ContinuousLinearMap.id ℂ H - P) = 0 := by
  induction L with
  | nil =>
    refine ⟨by simp [ContinuousLinearMap.one_def], by simp [ContinuousLinearMap.one_def],
      by simp [ContinuousLinearMap.one_def]⟩
  | cons r L ih =>
    rcases ih with ⟨hmem, hRe, heR⟩
    set R : H →L[ℂ] H := (L.map fun (s : ℝ) ↦ ContinuousLinearMap.id ℂ H - (s : ℂ)⁻¹ • A).prod
    have hprod : ((r :: L).map fun (s : ℝ) ↦ ContinuousLinearMap.id ℂ H - (s : ℂ)⁻¹ • A).prod =
        (ContinuousLinearMap.id ℂ H - (r : ℂ)⁻¹ • A).comp R := by
      simp only [List.map_cons, List.prod_cons]
      rfl
    have hdecomp : ContinuousLinearMap.id ℂ H -
        (ContinuousLinearMap.id ℂ H - (r : ℂ)⁻¹ • A).comp R =
        (ContinuousLinearMap.id ℂ H - R) + (r : ℂ)⁻¹ • A -
          ((r : ℂ)⁻¹ • A).comp (ContinuousLinearMap.id ℂ H - R) := by
      ext x
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_apply, map_sub]
      abel
    dsimp only
    rw [hprod, hdecomp]
    refine ⟨?_, ?_, ?_⟩
    · exact Submodule.sub_mem _ (Submodule.add_mem _ hmem (Submodule.smul_mem _ _ hA))
        (hcomp _ (Submodule.smul_mem _ _ hA) _ hmem)
    · rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp, hRe,
        ContinuousLinearMap.smul_comp, hAe, smul_zero, ContinuousLinearMap.comp_assoc, hRe,
        ContinuousLinearMap.comp_zero, add_zero, sub_zero]
    · rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add, heR,
        ContinuousLinearMap.comp_smul, heA, smul_zero, ← ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_smul, heA, smul_zero, ContinuousLinearMap.zero_comp,
        add_zero, sub_zero]

private theorem spectralProd_apply_eigenvector {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {v : H} {μ : ℝ} (hv : A v = (μ : ℂ) • v) (L : List ℝ) :
    ((L.map fun (r : ℝ) ↦ ContinuousLinearMap.id ℂ H - (r : ℂ)⁻¹ • A).prod) v =
      (L.map fun (r : ℝ) ↦ (1 - (r : ℂ)⁻¹ * (μ : ℂ))).prod • v := by
  induction L with
  | nil => simp [ContinuousLinearMap.one_def]
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons]
    change (ContinuousLinearMap.id ℂ H - (r : ℂ)⁻¹ • A)
        (((L.map fun (s : ℝ) ↦ ContinuousLinearMap.id ℂ H - (s : ℂ)⁻¹ • A).prod) v) = _
    have hstep : (ContinuousLinearMap.id ℂ H - (r : ℂ)⁻¹ • A) v =
        (1 - (r : ℂ)⁻¹ * (μ : ℂ)) • v := by
      rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, hv,
        smul_smul, sub_smul, one_smul]
    rw [ih, map_smul, hstep, smul_smul, mul_comm]

private theorem exists_unit_of_starSubalgebra {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (J : Submodule ℂ (H →L[ℂ] H))
    (hcomp : ∀ S ∈ J, ∀ T ∈ J, S.comp T ∈ J)
    (hadj : ∀ T ∈ J, T.adjoint ∈ J) :
    let P := (⨆ T ∈ J, LinearMap.range T.toLinearMap).starProjection
    P ∈ J ∧ ∀ T ∈ J, T.comp P = T ∧ P.comp T = T := by
  classical
  let IsProj : (H →L[ℂ] H) → Prop := fun e ↦ e ∈ J ∧ e.comp e = e ∧ e.adjoint = e
  let D : Finset ℕ := (Finset.range (Module.finrank ℂ H + 1)).filter fun d ↦
    ∃ e, IsProj e ∧ Module.finrank ℂ (LinearMap.range e.toLinearMap) = d
  have hD_ne : D.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), 0, ?_, ?_⟩⟩
    · exact ⟨Submodule.zero_mem J, by simp, by simp⟩
    · simp
  rcases Finset.exists_max_image D id hD_ne with ⟨dmax, hdmax, hmax⟩
  rcases (Finset.mem_filter.mp hdmax).2 with ⟨e, ⟨heJ, he_idemp, he_adj⟩, he_rank⟩
  have hright : ∀ T ∈ J, T.comp e = T := by
    intro T hT
    set S : H →L[ℂ] H := T - T.comp e
    have hSJ : S ∈ J := Submodule.sub_mem J hT (hcomp T hT e heJ)
    set A : H →L[ℂ] H := S.adjoint.comp S
    have hAJ : A ∈ J := hcomp _ (hadj S hSJ) S hSJ
    have hA_adj : A.adjoint = A := by
      simp [A]
    have hSe : S.comp e = 0 := by
      simp [S, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, he_idemp]
    have hAe : A.comp e = 0 := by
      rw [show A.comp e = S.adjoint.comp (S.comp e) from ContinuousLinearMap.comp_assoc _ _ _,
        hSe, ContinuousLinearMap.comp_zero]
    have heA : e.comp A = 0 := by
      have h := congrArg ContinuousLinearMap.adjoint hAe
      simpa [ContinuousLinearMap.adjoint_comp, hA_adj, he_adj] using h
    have hA_zero : A = 0 := by
      by_contra hAne
      have hAsym : A.toLinearMap.IsSymmetric := fun x y ↦ by
        change ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_right, hA_adj]
      let n := Module.finrank ℂ H
      let b := hAsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
      let μ := hAsym.eigenvalues (rfl : Module.finrank ℂ H = n)
      have hAb : ∀ i : Fin n, A (b i) = (μ i : ℂ) • b i := fun i ↦
        hAsym.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = n) i
      have hex_ne : ∃ i₀ : Fin n, μ i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hAne
        apply ContinuousLinearMap.coe_inj.mp
        apply b.toBasis.ext
        intro i
        simp [hAb i, hall i]
      rcases hex_ne with ⟨i₀, hi₀⟩
      let L : List ℝ := ((Finset.univ.image μ).erase 0).toList
      set Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H -
        (L.map fun (r : ℝ) ↦ ContinuousLinearMap.id ℂ H - (r : ℂ)⁻¹ • A).prod
      have ⟨hQJ, hQe, heQ⟩ := spectralProj_aux J hcomp hAJ hAe heA L
      have hQb : ∀ i : Fin n, Q (b i) = if μ i = 0 then 0 else b i := fun i ↦ by
        simp only [Q, sub_apply, ContinuousLinearMap.id_apply,
          spectralProd_apply_eigenvector (hAb i) L]
        by_cases hμ : μ i = 0
        · simp [hμ]
        · have hmem : μ i ∈ L := Finset.mem_toList.mpr
            (Finset.mem_erase.mpr ⟨hμ, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
          have hprod0 : (L.map fun (r : ℝ) ↦ (1 - (r : ℂ)⁻¹ * (μ i : ℂ))).prod = 0 :=
            List.prod_eq_zero (List.mem_map.mpr ⟨μ i, hmem, by
              have hc : (μ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
              simp [inv_mul_cancel₀ hc]⟩)
          simp [hμ, hprod0]
      have hQ_idemp : Q.comp Q = Q := by
        apply ContinuousLinearMap.coe_inj.mp
        apply b.toBasis.ext
        intro i
        change Q (Q (b i)) = Q (b i)
        rw [hQb i]
        split_ifs with hμ
        · simp
        · rw [hQb i, ite_eq_right_iff.mpr fun h ↦ absurd h hμ]
      have hQ_adj : Q.adjoint = Q := by
        symm
        rw [ContinuousLinearMap.eq_adjoint_iff]
        have hbasis : ∀ i j : Fin n, ⟪Q (b i), b j⟫_ℂ = ⟪b i, Q (b j)⟫_ℂ := fun i j ↦ by
          rw [hQb i, hQb j]
          split_ifs with h1 h2 h3
          · simp
          · simp [b.orthonormal.inner_eq_zero (show i ≠ j from fun h ↦ h2 (h ▸ h1))]
          · simp [b.orthonormal.inner_eq_zero (show i ≠ j from fun h ↦ h1 (h ▸ h3))]
          · rfl
        intro x y
        rw [← b.sum_repr' x, ← b.sum_repr' y]
        simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
          hbasis]
      have heQ_proj : IsProj (e + Q) := by
        refine ⟨Submodule.add_mem J heJ hQJ, ?_, ?_⟩
        · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.comp_add, he_idemp, heQ, hQe, hQ_idemp, add_zero, zero_add]
        · rw [map_add, he_adj, hQ_adj]
      have hlt_sub : LinearMap.range e.toLinearMap < LinearMap.range (e + Q).toLinearMap := by
        rw [lt_iff_le_and_ne]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          refine ⟨e x, ?_⟩
          change e (e x) + Q (e x) = e x
          rw [← ContinuousLinearMap.comp_apply, he_idemp,
            ← ContinuousLinearMap.comp_apply, hQe, zero_apply, add_zero]
        · intro heq
          have hb_in : b i₀ ∈ LinearMap.range (e + Q).toLinearMap := by
            refine ⟨Q (b i₀), ?_⟩
            change e (Q (b i₀)) + Q (Q (b i₀)) = b i₀
            rw [← ContinuousLinearMap.comp_apply, heQ, zero_apply, zero_add,
              ← ContinuousLinearMap.comp_apply, hQ_idemp, hQb i₀,
              ite_eq_right_iff.mpr fun h ↦ absurd h hi₀]
          rw [← heq] at hb_in
          rcases hb_in with ⟨x, hx⟩
          have h0 : Q (b i₀) = 0 := by
            rw [← hx]
            change Q (e x) = 0
            rw [← ContinuousLinearMap.comp_apply, hQe, zero_apply]
          rw [hQb i₀, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀] at h0
          exact b.orthonormal.ne_zero i₀ h0
      have hlt_rank : Module.finrank ℂ (LinearMap.range e.toLinearMap) <
          Module.finrank ℂ (LinearMap.range (e + Q).toLinearMap) :=
        Submodule.finrank_lt_finrank_of_lt hlt_sub
      have hmemD : Module.finrank ℂ (LinearMap.range (e + Q).toLinearMap) ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Submodule.finrank_le _)), e + Q, heQ_proj, rfl⟩
      have hle : Module.finrank ℂ (LinearMap.range (e + Q).toLinearMap) ≤ dmax := hmax _ hmemD
      omega
    have hS0 : S = 0 := eq_zero_of_adjoint_comp_eq_zero hA_zero
    exact (sub_eq_zero.mp hS0).symm
  have hleft : ∀ T ∈ J, e.comp T = T := fun T hT ↦ by
    have h := congrArg ContinuousLinearMap.adjoint (hright T.adjoint (hadj T hT))
    simpa [ContinuousLinearMap.adjoint_comp, he_adj] using h
  have hrange : LinearMap.range e.toLinearMap = ⨆ T ∈ J, LinearMap.range T.toLinearMap := by
    apply le_antisymm
    · exact le_iSup₂ (f := fun T (_ : T ∈ J) ↦ LinearMap.range T.toLinearMap) e heJ
    · refine iSup₂_le fun T hT ↦ ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨T x, by change e (T x) = T x; rw [← ContinuousLinearMap.comp_apply, hleft T hT]⟩
  have hPeq : (⨆ T ∈ J, LinearMap.range T.toLinearMap).starProjection = e := by
    rw [← hrange]
    exact starProjection_eq_self_of_idemp_adj he_idemp he_adj
  exact ⟨hPeq.symm ▸ heJ, fun T hT ↦ ⟨hPeq.symm ▸ hright T hT, hPeq.symm ▸ hleft T hT⟩⟩

/-! ### Section 2: Lower-Through Ideal and Colored Jones–Wenzl Projections -/

/-- The lower-through ideal `tlLowSpan N inv c` in the Temperley–Lieb endomorphism algebra
`tlHomSpace N inv c c`, spanned by all morphisms factoring through a color word `w` of strictly
smaller length `s < k`. -/
noncomputable def tlLowSpan (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    Submodule ℂ
      (EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)) :=
  Submodule.span ℂ
    { T | ∃ (s : ℕ) (_ : s < k) (w : Fin s → α)
      (A : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N))
      (B : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin s → Fin N)),
      A ∈ tlHomSpace N inv c w ∧ B ∈ tlHomSpace N inv w c ∧ T = A.comp B }

theorem tlLowSpan_def (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    tlLowSpan N inv c = Submodule.span ℂ
      { T | ∃ (s : ℕ) (_ : s < k) (w : Fin s → α)
        (A : EuclideanSpace ℂ (Fin s → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N))
        (B : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin s → Fin N)),
        A ∈ tlHomSpace N inv c w ∧ B ∈ tlHomSpace N inv w c ∧ T = A.comp B } := by
  simp [tlLowSpan]

/-- Every element of `tlLowSpan N inv c` lies in `tlHomSpace N inv c c`. -/
theorem tlLowSpan_le_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    tlLowSpan N inv c ≤ tlHomSpace N inv c c := by
  rw [tlLowSpan_def, Submodule.span_le]
  rintro _ ⟨s, _, w, A, B, hA, hB, rfl⟩
  exact comp_mem_tlHomSpace N hinv hA hB

/-- `tlLowSpan N inv c` is closed under Hilbert-space adjoints. -/
theorem adjoint_mem_tlLowSpan (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c : Fin k → α}
    {T : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlLowSpan N inv c) :
    T.adjoint ∈ tlLowSpan N inv c := by
  rw [tlLowSpan_def] at hT ⊢
  induction hT using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, w, A, B, hA, hB, rfl⟩
    refine Submodule.subset_span ⟨s, hs, w, B.adjoint, A.adjoint,
      adjoint_mem_tlHomSpace N hinv hB, adjoint_mem_tlHomSpace N hinv hA, ?_⟩
    rw [ContinuousLinearMap.adjoint_comp]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- `tlLowSpan N inv c` is a left ideal in `tlHomSpace N inv c c`. -/
theorem comp_mem_tlLowSpan_left (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c : Fin k → α}
    {T S : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlHomSpace N inv c c) (hS : S ∈ tlLowSpan N inv c) :
    T.comp S ∈ tlLowSpan N inv c := by
  rw [tlLowSpan_def] at hS ⊢
  induction hS using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, w, A, B, hA, hB, rfl⟩
    refine Submodule.subset_span ⟨s, hs, w, T.comp A, B,
      comp_mem_tlHomSpace N hinv hT hA, hB, ?_⟩
    rw [ContinuousLinearMap.comp_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [ContinuousLinearMap.comp_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [ContinuousLinearMap.comp_smul]; exact Submodule.smul_mem _ a hx

/-- `tlLowSpan N inv c` is a right ideal in `tlHomSpace N inv c c`. -/
theorem comp_mem_tlLowSpan_right (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c : Fin k → α}
    {S T : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hS : S ∈ tlLowSpan N inv c) (hT : T ∈ tlHomSpace N inv c c) :
    S.comp T ∈ tlLowSpan N inv c := by
  have h := adjoint_mem_tlLowSpan N hinv
    (comp_mem_tlLowSpan_left N hinv (adjoint_mem_tlHomSpace N hinv hT)
      (adjoint_mem_tlLowSpan N hinv hS))
  simpa [ContinuousLinearMap.adjoint_comp] using h

/-- Every diagram operator in `tlHomSpace N inv c c` with strictly fewer than `k` through-strands
lies in `tlLowSpan N inv c`. -/
theorem diagramOp_mem_tlLowSpan_of_throughCount_lt (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c : Fin k → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + k)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c))
    (hlt : throughCount k k π < k) :
    diagramOp N π ∈ tlLowSpan N inv c := by
  rcases exists_through_factorization N hinv hπ with ⟨s, w, L, R, hs, _, _, hL, hR, hdiag⟩
  rw [tlLowSpan_def]
  exact Submodule.subset_span ⟨s, hs ▸ hlt, w, L, R.adjoint, hL,
    adjoint_mem_tlHomSpace N hinv hR, hdiag⟩

/-- The colored Jones–Wenzl subspace `jwSub N inv c`, defined as the orthogonal complement of the
ranges of all lower-through Temperley–Lieb morphisms. -/
noncomputable def jwSub (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    Submodule ℂ (EuclideanSpace ℂ (Fin k → Fin N)) :=
  (⨆ T ∈ tlLowSpan N inv c, LinearMap.range T.toLinearMap)ᗮ

theorem jwSub_def (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    jwSub N inv c = (⨆ T ∈ tlLowSpan N inv c, LinearMap.range T.toLinearMap)ᗮ := by
  simp [jwSub]

/-- The colored Jones–Wenzl projection `jwProj N inv c`, defined as the orthogonal projection onto
`jwSub N inv c`. -/
noncomputable def jwProj (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N) :=
  (jwSub N inv c).starProjection

theorem jwProj_def (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    jwProj N inv c = (jwSub N inv c).starProjection := by
  simp [jwProj]

private theorem lowProj_spec (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    let e := (⨆ T ∈ tlLowSpan N inv c, LinearMap.range T.toLinearMap).starProjection
    e ∈ tlLowSpan N inv c ∧ ∀ T ∈ tlLowSpan N inv c, T.comp e = T ∧ e.comp T = T :=
  exists_unit_of_starSubalgebra (tlLowSpan N inv c)
    (fun _ hS _ hT ↦ comp_mem_tlLowSpan_left N hinv (tlLowSpan_le_tlHomSpace N hinv c hS) hT)
    (fun _ hT ↦ adjoint_mem_tlLowSpan N hinv hT)

private theorem jwProj_eq_id_sub_lowProj (N : ℕ) {α : Type*} (inv : α → α)
    {k : ℕ} (c : Fin k → α) :
    jwProj N inv c = ContinuousLinearMap.id ℂ _ -
      (⨆ T ∈ tlLowSpan N inv c, LinearMap.range T.toLinearMap).starProjection := by
  rw [jwProj_def, jwSub_def, Submodule.starProjection_orthogonal]

/-- The colored Jones–Wenzl projection `jwProj N inv c` belongs to `tlHomSpace N inv c c`. -/
theorem jwProj_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    jwProj N inv c ∈ tlHomSpace N inv c c := by
  rw [jwProj_eq_id_sub_lowProj]
  exact Submodule.sub_mem _ (id_mem_tlHomSpace N hinv c)
    (tlLowSpan_le_tlHomSpace N hinv c (lowProj_spec N hinv c).1)

/-- The complementary projection `id - jwProj N inv c` belongs to `tlLowSpan N inv c`. -/
theorem id_sub_jwProj_mem_tlLowSpan (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    ContinuousLinearMap.id ℂ _ - jwProj N inv c ∈ tlLowSpan N inv c := by
  rw [jwProj_eq_id_sub_lowProj, sub_sub_cancel]
  exact (lowProj_spec N hinv c).1

/-- `jwProj N inv c` is idempotent. -/
@[simp]
theorem jwProj_comp_jwProj (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    (jwProj N inv c).comp (jwProj N inv c) = jwProj N inv c := by
  ext x : 1
  rw [jwProj_def, ContinuousLinearMap.comp_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)

/-- `jwProj N inv c` is self-adjoint. -/
@[simp]
theorem adjoint_jwProj (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    (jwProj N inv c).adjoint = jwProj N inv c := by
  rw [jwProj_def]
  exact adjoint_starProjection_eq _

/-- `jwProj N inv c` annihilates every element of `tlLowSpan N inv c` on the left. -/
theorem jwProj_comp_eq_zero_of_mem_tlLowSpan (N : ℕ) {α : Type*} {inv : α → α}
    {k : ℕ} {c : Fin k → α}
    {T : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlLowSpan N inv c) :
    (jwProj N inv c).comp T = 0 := by
  ext x : 1
  rw [jwProj_def, jwSub_def, ContinuousLinearMap.comp_apply, zero_apply]
  refine Submodule.starProjection_orthogonal_apply_eq_zero ?_
  exact le_iSup₂ (f := fun S (_ : S ∈ tlLowSpan N inv c) ↦ LinearMap.range S.toLinearMap) T hT
    ⟨x, rfl⟩

/-- `jwProj N inv c` annihilates every element of `tlLowSpan N inv c` on the right. -/
theorem comp_jwProj_eq_zero_of_mem_tlLowSpan (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} {c : Fin k → α}
    {T : EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)}
    (hT : T ∈ tlLowSpan N inv c) :
    T.comp (jwProj N inv c) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint
    (jwProj_comp_eq_zero_of_mem_tlLowSpan N (adjoint_mem_tlLowSpan N hinv hT))
  simpa [ContinuousLinearMap.adjoint_comp] using h

/-- Every color-matched adjacent cap annihilates `jwProj N inv c` on the left. -/
theorem capAdjCLM_comp_jwProj_eq_zero (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ)) :
    (capAdjCLM N p).comp (jwProj N inv c) = 0 := by
  apply eq_zero_of_adjoint_comp_eq_zero
  rw [ContinuousLinearMap.adjoint_comp, adjoint_jwProj, adjoint_capAdjCLM,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (cupAdjCLM N p)]
  have hmem : (cupAdjCLM N p).comp (capAdjCLM N p) ∈ tlLowSpan N inv c := by
    rw [tlLowSpan_def]
    exact Submodule.subset_span ⟨m, by omega, c ∘ skipAdj p, cupAdjCLM N p, capAdjCLM N p,
      cupAdjCLM_mem_tlHomSpace N hinv hc, capAdjCLM_mem_tlHomSpace N hinv hc, rfl⟩
  rw [comp_jwProj_eq_zero_of_mem_tlLowSpan N hinv hmem, ContinuousLinearMap.comp_zero]

/-- `jwProj N inv c` annihilates every color-matched adjacent cup on the right. -/
theorem jwProj_comp_cupAdjCLM_eq_zero (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ)) :
    (jwProj N inv c).comp (cupAdjCLM N p) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (capAdjCLM_comp_jwProj_eq_zero N hinv hc)
  simpa [ContinuousLinearMap.adjoint_comp, adjoint_capAdjCLM] using h

/-- For words of length `k < 2`, the Jones–Wenzl subspace `jwSub N inv c` is the whole space. -/
theorem jwSub_eq_top_of_lt_two (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (hk : k < 2)
    (c : Fin k → α) : jwSub N inv c = ⊤ := by
  rw [jwSub_def]
  have hbot : tlLowSpan N inv c = ⊥ := by
    rw [tlLowSpan_def, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨s, hs, w, A, B, hA, -, rfl⟩
    have hA0 : A = 0 := by
      rw [tlHomSpace_eq_span_diagramOp] at hA
      have hempty : (invPairings inv (invRevAppend inv c w) :
          Set (Finpartition (Finset.univ : Finset (Fin (k + s))))) = ∅ := by
        ext π
        simp only [Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
        intro hπ
        have hp := (isInvPairing_iff inv (invRevAppend inv c w) π).mp (mem_invPairings.mp hπ)
        have hlt : throughCount k s π < k := (throughCount_le_right hp.2.1).trans_lt hs
        have h2 := two_le_left_of_throughCount_lt hp.2.1 hlt
        omega
      rw [hempty, Set.image_empty, Submodule.span_empty] at hA
      exact (Submodule.mem_bot ℂ).mp hA
    simp [hA0]
  rw [hbot]
  have hsup : (⨆ T ∈ (⊥ : Submodule ℂ
      (EuclideanSpace ℂ (Fin k → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N))),
      LinearMap.range T.toLinearMap) = ⊥ := by
    rw [eq_bot_iff]
    refine iSup₂_le fun T hT ↦ ?_
    rw [(Submodule.mem_bot ℂ).mp hT]
    simp
  rw [hsup, Submodule.bot_orthogonal_eq_top]

/-- A vector killed by all color-matched adjacent caps lies in the colored Jones–Wenzl subspace
`jwSub N inv c`. -/
theorem mem_jwSub_of_forall_capAdjCLM_eq_zero (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α}
    {v : EuclideanSpace ℂ (Fin (m + 2) → Fin N)}
    (hv : ∀ p : Fin (m + 1), c p.castSucc = inv (c p.succ) → capAdjCLM N p v = 0) :
    v ∈ jwSub N inv c := by
  rw [jwSub_def, Submodule.mem_orthogonal]
  intro u hu
  have hle : (⨆ T ∈ tlLowSpan N inv c, LinearMap.range T.toLinearMap) ≤ (ℂ ∙ v)ᗮ := by
    refine iSup₂_le fun T hT ↦ ?_
    rw [tlLowSpan_def] at hT
    induction hT using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, w, A, B, hA, -, rfl⟩
      rintro _ ⟨y, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hA_orth : ∀ z : EuclideanSpace ℂ (Fin s → Fin N), ⟪v, A z⟫_ℂ = 0 := by
        rw [tlHomSpace_eq_span_diagramOp] at hA
        induction hA using Submodule.span_induction with
        | mem d hd =>
          rcases hd with ⟨π, hπ, rfl⟩
          intro z
          have hp := (isInvPairing_iff inv (invRevAppend inv c w) π).mp (mem_invPairings.mp hπ)
          have hlt : throughCount (m + 2) s π < m + 2 :=
            (throughCount_le_right hp.2.1).trans_lt hs
          rcases exists_innermost_left_cup N hinv hπ hlt with ⟨p, hc, π', -, hdiag⟩
          rw [hdiag, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
            adjoint_cupAdjCLM, hv p hc, inner_zero_left]
        | zero => intro _; simp
        | add d₁ d₂ _ _ hd₁ hd₂ => intro z; simp [inner_add_right, hd₁ z, hd₂ z]
        | smul a d _ hd => intro z; simp [inner_smul_right, hd z]
      exact hA_orth (B y)
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      rintro _ ⟨y, rfl⟩
      exact Submodule.add_mem _ (hx₁ ⟨y, rfl⟩) (hx₂ ⟨y, rfl⟩)
    | smul a x _ hx =>
      rintro _ ⟨y, rfl⟩
      exact Submodule.smul_mem _ a (hx ⟨y, rfl⟩)
  have hmem : u ∈ (ℂ ∙ v)ᗮ := hle hu
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
  exact hmem

/-! ### Section 3: Non-Vanishing and Positive Trace of `jwProj` for `N ≥ 2` -/

/-- The canonical isotropic tensor `((e₀ + i e₁)^{⊗ k}) ∈ (ℂ^N)^{⊗ k}` for `N ≥ 2`, annihilated
by every adjacent cap operator. -/
noncomputable def isoVec (N : ℕ) (hN : 2 ≤ N) (k : ℕ) : EuclideanSpace ℂ (Fin k → Fin N) :=
  WithLp.toLp 2 (fun i : Fin k → Fin N ↦
    ∏ t : Fin k, if i t = ⟨0, by omega⟩ then (1 : ℂ)
      else if i t = ⟨1, by omega⟩ then Complex.I else 0)

@[simp]
theorem isoVec_apply (N : ℕ) (hN : 2 ≤ N) (k : ℕ) (i : Fin k → Fin N) :
    isoVec N hN k i = ∏ t : Fin k, if i t = ⟨0, by omega⟩ then (1 : ℂ)
      else if i t = ⟨1, by omega⟩ then Complex.I else 0 := by
  simp [isoVec]

/-- The isotropic vector `isoVec N hN k` is nonzero. -/
theorem isoVec_ne_zero (N : ℕ) (hN : 2 ≤ N) (k : ℕ) : isoVec N hN k ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin k → Fin N) ↦ v (fun _ ↦ ⟨0, by omega⟩)) h
  simp only [isoVec_apply, ↓reduceIte, Finset.prod_const_one, PiLp.zero_apply] at h0
  exact one_ne_zero h0

/-- Every adjacent cap operator annihilates `isoVec N hN (m + 2)`. -/
theorem capAdjCLM_isoVec (N : ℕ) (hN : 2 ≤ N) {m : ℕ} (p : Fin (m + 1)) :
    capAdjCLM N p (isoVec N hN (m + 2)) = 0 := by
  let f : Fin N → ℂ := fun x ↦
    if x = ⟨0, by omega⟩ then (1 : ℂ) else if x = ⟨1, by omega⟩ then Complex.I else 0
  ext j
  rw [capAdjCLM_apply, PiLp.zero_apply]
  let S₁ : Finset (Fin (m + 2)) := Finset.univ.erase p.castSucc
  let S₂ : Finset (Fin (m + 2)) := S₁.erase p.succ
  have hp_mem : p.succ ∈ S₁ := Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
  have hterm : ∀ r : Fin N,
      isoVec N hN (m + 2) (extendAdj p j r) =
        (f r * f r) * ∏ t ∈ S₂, f (extendAdj p j ⟨0, by omega⟩ t) := fun r ↦ by
    rw [isoVec_apply]
    change (∏ t : Fin (m + 2), f (extendAdj p j r t)) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.castSucc),
      ← Finset.mul_prod_erase S₁ _ hp_mem, extendAdj_castSucc, extendAdj_succ, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have ht1 : t ≠ p.succ := (Finset.mem_erase.mp ht).1
    have ht2 : t ≠ p.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have hval1 : t.val ≠ p.val := fun h ↦ ht2 (Fin.ext h)
    have hval2 : t.val ≠ p.val + 1 := fun h ↦ ht1 (Fin.ext h)
    have hpre : ∃ s : Fin m, skipAdj p s = t := by
      by_cases hlt : t.val < p.val
      · refine ⟨⟨t.val, by omega⟩, Fin.ext ?_⟩
        rw [val_skipAdj]
        simp [hlt]
      · refine ⟨⟨t.val - 2, by omega⟩, Fin.ext ?_⟩
        rw [val_skipAdj]
        have hge : ¬ t.val - 2 < p.val := by omega
        simp [hge]
        omega
    rcases hpre with ⟨s, rfl⟩
    rw [extendAdj_skipAdj, extendAdj_skipAdj]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  have hsum0 : ∑ r : Fin N, f r * f r = 0 := by
    let z0 : Fin N := ⟨0, by omega⟩
    let z1 : Fin N := ⟨1, by omega⟩
    have hne : z1 ≠ z0 := by simp [z0, z1, Fin.ext_iff]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0),
      ← Finset.add_sum_erase (Finset.univ.erase z0) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z1⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase z0).erase z1, f r * f r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : r ≠ z1 := (Finset.mem_erase.mp hr).1
      have hr0 : r ≠ z0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [f, z0, z1, hr0, hr1]
    rw [hrest, add_zero]
    simp [f, z0, z1, hne, Complex.I_mul_I]
  rw [hsum0, zero_mul]

/-- For `N ≥ 2`, the isotropic vector lies in every colored Jones–Wenzl subspace `jwSub N inv c`. -/
theorem isoVec_mem_jwSub {N : ℕ} (hN : 2 ≤ N) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    isoVec N hN k ∈ jwSub N inv c := by
  match k with
  | 0 => rw [jwSub_eq_top_of_lt_two N inv (by omega) c]; trivial
  | 1 => rw [jwSub_eq_top_of_lt_two N inv (by omega) c]; trivial
  | m + 2 =>
    exact mem_jwSub_of_forall_capAdjCLM_eq_zero N hinv fun p _ ↦ capAdjCLM_isoVec N hN p

/-- For `N ≥ 2`, every colored Jones–Wenzl subspace `jwSub N inv c` has dimension at least `1`. -/
theorem one_le_finrank_jwSub {N : ℕ} (hN : 2 ≤ N) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    1 ≤ Module.finrank ℂ (jwSub N inv c) := by
  have hpos : 0 < Module.finrank ℂ (jwSub N inv c) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨isoVec N hN k, isoVec_mem_jwSub hN hinv c⟩,
      fun h ↦ isoVec_ne_zero N hN k (congrArg Subtype.val h)⟩
  exact hpos

/-- The trace of `jwProj N inv c` equals the dimension of `jwSub N inv c`. -/
theorem trace_jwProj_eq_finrank (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    LinearMap.trace ℂ _ (jwProj N inv c).toLinearMap = (Module.finrank ℂ (jwSub N inv c) : ℂ) := by
  set U := jwSub N inv c
  have hcomp : (jwProj N inv c).toLinearMap =
      U.subtype.comp U.orthogonalProjectionOnto.toLinearMap := by
    ext x : 1
    rfl
  rw [hcomp, LinearMap.trace_comp_comm']
  have hid : U.orthogonalProjectionOnto.toLinearMap.comp U.subtype = LinearMap.id := by
    ext u : 1
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u
  rw [hid, LinearMap.trace_id]

/-- For `N ≥ 2`, the colored Jones–Wenzl projection has nonzero trace. -/
theorem trace_jwProj_ne_zero {N : ℕ} (hN : 2 ≤ N) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {k : ℕ} (c : Fin k → α) :
    LinearMap.trace ℂ _ (jwProj N inv c).toLinearMap ≠ 0 := by
  rw [trace_jwProj_eq_finrank]
  have h1 := one_le_finrank_jwSub hN hinv c
  exact Nat.cast_ne_zero.mpr (by omega)

end PaperLib.CStarAlgebra
