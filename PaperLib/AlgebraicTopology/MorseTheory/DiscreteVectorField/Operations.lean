module

public import PaperLib.AlgebraicTopology.MorseTheory.DiscreteVectorField.CWRealization
public import PaperLib.AlgebraicTopology.MorseTheory.DiscreteVectorField.Reduction

/-!
# Cohomology Generators, Duality, and Completion of HDVFs

This module develops cohomology generators `(f_q^*(γ))_{γ ∈ C_q}`, the dual HDVF `(S^*, P^*, C^*)`
on the dual complex `K.dual`, and completion of an HDVF on a subcomplex `L ≤ K` to a perfect HDVF
on `K`.

## Main declarations

* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.coGenerator`: cohomology generator
  `f_q^*(γ) ∈ K_q`.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.isCohomologyBasis_of_isPerfect`: in a perfect
  HDVF, `(f_q^*(γ))_{γ ∈ C_q}` is a `q`-cohomology basis of `K`.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.dual` and `HDVF.dual_isPerfect`: dual HDVF
  `(S^*, P^*, C^*)` on `K.dual`, preserving perfection and exchanging primal cohomology with dual
  homology.
* `PaperLib.AlgebraicTopology.CellularComplex.HDVF.exists_perfect_extension` and
  `PaperLib.AlgebraicTopology.CellularComplex.exists_perfect`: completion of any HDVF on a
  subcomplex to a perfect HDVF on `K`, and unconditional existence of perfect HDVFs.

## References

* Aldo Gonzalez-Lorenzo, Alexandra Bac, Jean-Luc Mari, and Pedro Real (2017),
  "Allowing cycles in discrete Morse theory", Topology and its Applications 228,
  `doi:10.1016/j.topol.2017.05.008`.
* Robin Forman (1998), "Morse Theory for Cell Complexes", Advances in Mathematics 134(1),
  `doi:10.1006/aima.1997.1650`.
* Allen Hatcher (2002), "Algebraic Topology", Cambridge University Press, `ISBN 0-521-79540-0`.
* Charles A. Weibel (1994), "An Introduction to Homological Algebra", Cambridge University Press,
  `doi:10.1017/cbo9781139644136`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

namespace CellularComplex

variable {F : Type*} [Field F] {K : CellularComplex F}

private lemma coe_inclCells_apply (K : CellularComplex F) {q : ℕ} (A : Finset (K.Cell q))
    (x : K.spanCells A) :
    K.inclCells A x = (x : K.Chain q) := rfl

private lemma spanCells_mono (K : CellularComplex F) {q : ℕ} {A B : Finset (K.Cell q)}
    (hAB : A ⊆ B) {x : K.Chain q} (hx : x ∈ K.spanCells A) : x ∈ K.spanCells B :=
  (K.mem_spanCells_iff B x).mpr (Finset.Subset.trans ((K.mem_spanCells_iff A x).mp hx) hAB)

@[simp]
private lemma coe_blockBoundaryDeg_apply (K : CellularComplex F) (q : ℕ)
    (A : Finset (K.Cell (q + 1))) (B : Finset (K.Cell q)) (x : K.spanCells A) :
    (K.blockBoundaryDeg q A B x : K.Chain q) =
      (K.projCells B (K.boundary (q + 1) x.1) : K.Chain q) := rfl

namespace HDVF

/-! ### 1. Cohomology Generators -/

section CohomologyGenerators

/-- Cohomology generator `f_q^*(γ) ∈ K_q` associated to a critical `q`-cell `γ ∈ C_q`. -/
def coGenerator (X : HDVF K) (q : ℕ) (γ : X.critical q) : K.Chain q :=
  K.transposeMap ((K.inclCells (X.critical q)).comp (X.fMap q))
    (K.inclCells (X.critical q) (X.criticalChainEquiv q (Finsupp.single γ 1)))

lemma coGenerator_def (X : HDVF K) (q : ℕ) (γ : X.critical q) :
    X.coGenerator q γ =
      K.transposeMap ((K.inclCells (X.critical q)).comp (X.fMap q))
        (K.inclCells (X.critical q) (X.criticalChainEquiv q (Finsupp.single γ 1))) := by
  rfl

lemma pairing_coGenerator (X : HDVF K) (q : ℕ) (γ : X.critical q) (w : K.Chain q) :
    K.pairing q (X.coGenerator q γ) w = (X.fMap q w : K.Chain q) γ.1 := by
  rw [X.coGenerator_def, K.pairing_transposeMap, LinearMap.comp_apply, K.coe_inclCells_apply,
    K.coe_inclCells_apply, X.criticalChainEquiv_single, K.pairing_single_left]

lemma coGenerator_eq_canonicalCocycle (X : HDVF K) (q : ℕ) (γ : X.critical q) :
    X.coGenerator q γ = X.canonicalCocycle q (Finsupp.single γ.1 1) := by
  rw [← sub_eq_zero]
  apply K.eq_zero_of_forall_pairing_eq_zero
  intro w
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, X.pairing_coGenerator, canonicalCocycle_apply,
    map_sub, LinearMap.sub_apply]
  have h1 : (X.fMap q w : K.Chain q) γ.1 =
      w γ.1 - (K.boundaryStep q (X.hMap q w)) γ.1 := by
    rw [X.fMap_def]
    change (K.projCells (X.critical q) w : K.Chain q) γ.1 -
      (K.projCells (X.critical q) (K.boundaryStep q (X.hMap q w)) : K.Chain q) γ.1 = _
    simp [K.coe_projCells_apply, γ.2]
  have h2 : K.pairing q (Finsupp.single γ.1 1) w -
      K.pairing q (X.hDualMap q (K.coboundary q (Finsupp.single γ.1 1))) w =
      w γ.1 - (K.boundaryStep q (X.hMap q w)) γ.1 := by
    rw [K.pairing_single_left, X.hDualMap_def, K.pairing_transposeMap, K.pairing_coboundary,
      ← K.boundaryStep_eq, K.pairing_single_left]
  exact h1.trans h2.symm

lemma coGenerator_mem_cocycles (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ) (γ : X.critical q) :
    X.coGenerator q γ ∈ K.Cocycles q := by
  rw [X.coGenerator_eq_canonicalCocycle]
  exact X.canonicalCocycle_mem_cocycles hperf q (Finsupp.single γ.1 1)

lemma pairing_coGenerator_generator (X : HDVF K) (q : ℕ) (γ γ₀ : X.critical q) :
    K.pairing q (X.coGenerator q γ) (X.generator q γ₀) = if γ = γ₀ then 1 else 0 := by
  rw [X.pairing_coGenerator, generator_def, X.fMap_comp_gMap, X.criticalChainEquiv_single]
  by_cases h : γ = γ₀
  · subst h
    simp
  · simp [h]

private lemma pairing_coboundary_cycle (q' : ℕ) (u : K.Chain q') {z : K.Chain (q' + 1)}
    (hz : z ∈ K.Cycles (q' + 1)) :
    K.pairing (q' + 1) (K.coboundary q' u) z = 0 := by
  rw [K.pairing_coboundary, LinearMap.mem_ker.mp hz, map_zero]

private lemma pairing_cocycle_eq_sum_coGenerator (X : HDVF K) (q : ℕ) {y : K.Chain q}
    (hy : y ∈ K.Cocycles q) (w : K.Chain q) :
    K.pairing q y w =
      K.pairing q (∑ γ : X.critical q, K.pairing q y (X.generator q γ) • X.coGenerator q γ) w +
        K.pairing q y (shiftedHomotopy X.hMap q (K.boundary q w)) := by
  have hw := X.gMap_fMap_add_boundaryStep_hMap q w
  conv_lhs => rw [← hw]
  rw [map_add, map_add]
  have hstep : K.pairing q y (K.boundaryStep q (X.hMap q w)) = 0 := by
    rw [K.boundaryStep_eq, ← K.pairing_coboundary, LinearMap.mem_ker.mp hy, map_zero,
      LinearMap.zero_apply]
  rw [hstep, add_zero]
  congr 1
  have hf : X.fMap q w =
      ∑ γ : X.critical q,
        (X.fMap q w : K.Chain q) γ.1 • X.criticalChainEquiv q (Finsupp.single γ 1) := by
    apply Subtype.ext
    ext τ
    rw [Submodule.coe_sum, Finsupp.finsetSum_apply]
    by_cases hτ : τ ∈ X.critical q
    · symm
      rw [Finset.sum_eq_single ⟨τ, hτ⟩
        (fun γ _ hγ ↦ by
          have hne : τ ≠ γ.1 := fun heq ↦ hγ (Subtype.ext heq.symm)
          simp only [Submodule.coe_smul, X.criticalChainEquiv_single, Finsupp.smul_single,
            smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [X.criticalChainEquiv_single]
    · have h0 : (X.fMap q w : K.Chain q) τ = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp (X.fMap q w).2 h)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      have hne : τ ≠ γ.1 := fun heq ↦ hτ (heq ▸ γ.2)
      simp only [Submodule.coe_smul, X.criticalChainEquiv_single, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hne]
  conv_lhs => rw [hf, map_sum, map_sum]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ← X.pairing_coGenerator q γ w, generator_def, mul_comm]

/-- In a perfect HDVF, `(f_q^*(γ))_{γ ∈ C_q}` is a `q`-cohomology basis of `K`. -/
theorem isCohomologyBasis_of_isPerfect (X : HDVF K) (hperf : X.IsPerfect) (q : ℕ) :
    K.IsCohomologyBasis (X.coGenerator q) := by
  have hcoc : ∀ γ : X.critical q, K.coboundary q (X.coGenerator q γ) = 0 :=
    fun γ ↦ LinearMap.mem_ker.mp (X.coGenerator_mem_cocycles hperf q γ)
  refine ⟨hcoc, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc γ₀
    have hsum_coc : K.coboundary q (∑ γ : X.critical q, c γ • X.coGenerator q γ) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun γ _ ↦ by rw [map_smul, hcoc γ, smul_zero]
    have hmem : (∑ γ : X.critical q, c γ • X.coGenerator q γ) ∈ K.Coboundaries q := by
      rw [← K.cohomologyClass_eq_zero_iff hsum_coc]
      have hcls : K.cohomologyClass q (∑ γ : X.critical q, c γ • X.coGenerator q γ) hsum_coc =
          ∑ γ : X.critical q, c γ • K.cohomologyClass q (X.coGenerator q γ) (hcoc γ) := by
        have hsub : (⟨∑ γ : X.critical q, c γ • X.coGenerator q γ, hsum_coc⟩ : K.Cocycles q) =
            ∑ γ : X.critical q, c γ • ⟨X.coGenerator q γ, hcoc γ⟩ := by
          apply Subtype.ext
          simp
        change (Submodule.mkQ ((K.Coboundaries q).comap (K.Cocycles q).subtype))
          (⟨∑ γ : X.critical q, c γ • X.coGenerator q γ, hsum_coc⟩ : K.Cocycles q) = _
        rw [hsub, map_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ map_smul _ _ _
      rw [hcls]
      exact hc
    have hgenZ : X.generator q γ₀ ∈ K.Cycles q := by
      rw [LinearMap.mem_ker, generator_def, X.boundary_gMap_eq, hperf q, LinearMap.zero_apply,
        map_zero]
    have hpair0 :
        K.pairing q (∑ γ : X.critical q, c γ • X.coGenerator q γ) (X.generator q γ₀) = 0 := by
      cases q with
      | zero =>
        rw [K.coboundaries_zero, Submodule.mem_bot] at hmem
        rw [hmem, map_zero, LinearMap.zero_apply]
      | succ q' =>
        rw [K.coboundaries_succ, LinearMap.mem_range] at hmem
        rcases hmem with ⟨u, hu⟩
        rw [← hu]
        exact pairing_coboundary_cycle q' u hgenZ
    rw [map_sum, LinearMap.coe_sum, Finset.sum_apply] at hpair0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, X.pairing_coGenerator_generator]
      at hpair0
    simpa using hpair0
  · rw [eq_top_iff]
    rintro z _
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      rcases y with ⟨y, hy⟩
      have hy' : K.coboundary q y = 0 := hy
      let y₀ : K.Chain q :=
        ∑ γ : X.critical q, K.pairing q y (X.generator q γ) • X.coGenerator q γ
      have hy₀ : K.coboundary q y₀ = 0 := by
        dsimp [y₀]
        rw [map_sum]
        exact Finset.sum_eq_zero fun γ _ ↦ by rw [map_smul, hcoc γ, smul_zero]
      have hdiff : y - y₀ ∈ K.Coboundaries q := by
        cases q with
        | zero =>
          rw [K.coboundaries_zero, Submodule.mem_bot]
          apply K.eq_zero_of_forall_pairing_eq_zero
          intro w
          rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
          dsimp only [y₀]
          have hp := X.pairing_cocycle_eq_sum_coGenerator 0 hy w
          rwa [shiftedHomotopy_zero, LinearMap.zero_apply, map_zero, add_zero] at hp
        | succ q' =>
          rw [K.coboundaries_succ, LinearMap.mem_range]
          refine ⟨X.hDualMap q' y, ?_⟩
          rw [← sub_eq_zero]
          apply K.eq_zero_of_forall_pairing_eq_zero
          intro w
          rw [map_sub, LinearMap.sub_apply, sub_eq_zero, K.pairing_coboundary,
            ← K.boundaryStep_eq, X.hDualMap_def, K.pairing_transposeMap, K.boundaryStep_eq,
            map_sub, LinearMap.sub_apply]
          dsimp only [y₀]
          have hp := X.pairing_cocycle_eq_sum_coGenerator (q' + 1) hy w
          rw [shiftedHomotopy_succ] at hp
          rw [hp]
          ring
      have hcls : (Submodule.Quotient.mk ⟨y, hy⟩ : K.Cohomology q) =
          ∑ γ : X.critical q, K.pairing q y (X.generator q γ) •
            K.cohomologyClass q (X.coGenerator q γ) (hcoc γ) := by
        change K.cohomologyClass q y hy' = _
        rw [(K.cohomologyClass_eq_iff hy' hy₀).mpr hdiff]
        have hy₀eq : (⟨y₀, hy₀⟩ : K.Cocycles q) = ∑ γ : X.critical q,
            K.pairing q y (X.generator q γ) • ⟨X.coGenerator q γ, hcoc γ⟩ := by
          apply Subtype.ext
          simp [y₀]
        change (Submodule.mkQ ((K.Coboundaries q).comap (K.Cocycles q).subtype))
          (⟨y₀, hy₀⟩ : K.Cocycles q) = _
        rw [hy₀eq, map_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ map_smul _ _ _
      rw [hcls]
      refine Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨γ, rfl⟩

end CohomologyGenerators

/-! ### 2. Dual HDVF -/

section DualHDVF

lemma primary_dimBound (X : HDVF K) : X.primary K.dimBound = ∅ := by
  ext τ
  simp only [Finset.notMem_empty, iff_false]
  intro hτ
  let p : K.spanCells (X.primary K.dimBound) := ⟨Finsupp.single τ 1, K.single_mem_spanCells hτ 1⟩
  obtain ⟨s, hs⟩ := (X.bijective_blockBoundary K.dimBound).2 p
  have hempty : IsEmpty (K.Cell (K.dimBound + 1)) := K.isEmpty_cell_of_gt (Nat.lt_succ_self _)
  have hs0 : s = 0 := by
    apply Subtype.ext
    ext σ
    exact False.elim (hempty.false σ)
  rw [hs0, map_zero] at hs
  have h0 : (p.1 : K.Chain K.dimBound) τ = 0 := congrArg (fun u : K.spanCells _ ↦ u.1 τ) hs.symm
  simp [p] at h0

lemma mem_finset_eqRec_iff {α : ℕ → Type*} {a b : ℕ} (h : a = b)
    (P : ∀ n, Finset (α n)) (x : α a) :
    (h ▸ x) ∈ P b ↔ x ∈ P a := by
  subst h
  rfl

private def spanCellsDualEquiv (K : CellularComplex F) (p q : ℕ) (hpq : p + q = K.dimBound)
    (A : Finset (K.Cell q)) :
    K.dual.spanCells ((Finset.univ : Finset (K.dual.Cell p)).filter
      (fun e ↦ K.dualCellEquivOfAdd p q hpq e ∈ A)) ≃ₗ[F] K.spanCells A where
  toFun u := ⟨K.dualChainEquivOfAdd p q hpq u.1, by
    rw [K.mem_spanCells_iff]
    intro τ hτ
    rw [Finsupp.mem_support_iff, K.dualChainEquivOfAdd_apply] at hτ
    have hmem := (K.dual.mem_spanCells_iff _ _).mp u.2 (Finsupp.mem_support_iff.mpr hτ)
    have hfilt := (Finset.mem_filter.mp hmem).2
    rwa [Equiv.apply_symm_apply] at hfilt⟩
  invFun v := ⟨(K.dualChainEquivOfAdd p q hpq).symm v.1, by
    rw [K.dual.mem_spanCells_iff]
    intro e he
    rw [Finsupp.mem_support_iff] at he
    have hsupp : (K.dualChainEquivOfAdd p q hpq).symm v.1 e =
        v.1 (K.dualCellEquivOfAdd p q hpq e) := by
      have happ := K.dualChainEquivOfAdd_apply p q hpq
        ((K.dualChainEquivOfAdd p q hpq).symm v.1) (K.dualCellEquivOfAdd p q hpq e)
      rw [LinearEquiv.apply_symm_apply, (K.dualCellEquivOfAdd p q hpq).symm_apply_apply] at happ
      exact happ.symm
    rw [hsupp] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (K.mem_spanCells_iff _ _).mp v.2
      (Finsupp.mem_support_iff.mpr he)⟩⟩
  left_inv u := by
    apply Subtype.ext
    exact (K.dualChainEquivOfAdd p q hpq).symm_apply_apply u.1
  right_inv v := by
    apply Subtype.ext
    exact (K.dualChainEquivOfAdd p q hpq).apply_symm_apply v.1
  map_add' u₁ u₂ := by
    apply Subtype.ext
    exact map_add (K.dualChainEquivOfAdd p q hpq) u₁.1 u₂.1
  map_smul' c u := by
    apply Subtype.ext
    exact map_smul (K.dualChainEquivOfAdd p q hpq) c u.1

private lemma pairing_spanCells_eq_zero_of_forall {m : ℕ} {A : Finset (K.Cell m)}
    {x : K.spanCells A} (hx : ∀ y : K.spanCells A, K.pairing m x.1 y.1 = 0) : x = 0 := by
  apply Subtype.ext
  ext τ
  rw [Submodule.coe_zero, Finsupp.zero_apply, ← K.pairing_single_right m x.1 τ]
  by_cases hτ : τ ∈ A
  · exact hx ⟨Finsupp.single τ 1, K.single_mem_spanCells hτ 1⟩
  · have h0 : x.1 τ = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp x.2 h)
    rw [K.pairing_single_right, h0]

private lemma pairing_projCells_left {m : ℕ} {B : Finset (K.Cell m)}
    (z : K.Chain m) (x : K.spanCells B) :
    K.pairing m (K.projCells B z).1 x.1 = K.pairing m z x.1 := by
  rw [K.pairing_def, K.pairing_def]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [K.coe_projCells_apply]
  split_ifs with hτ
  · rfl
  · have h0 : x.1 τ = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff _ _).mp x.2 h)
    simp [h0]

private lemma pairing_projCells_right {m : ℕ} {B : Finset (K.Cell m)}
    (y : K.spanCells B) (z : K.Chain m) :
    K.pairing m y.1 (K.projCells B z).1 = K.pairing m y.1 z := by
  rw [K.pairing_comm, pairing_projCells_left, K.pairing_comm]

private lemma bijective_transpose_of_linearEquiv {m n : ℕ} {A : Finset (K.Cell m)}
    {B : Finset (K.Cell n)} (φ : K.spanCells A ≃ₗ[F] K.spanCells B)
    (ψ : K.spanCells B →ₗ[F] K.spanCells A)
    (hadj : ∀ (y : K.spanCells B) (x : K.spanCells A),
      K.pairing m (ψ y).1 x.1 = K.pairing n y.1 (φ x).1) :
    Function.Bijective ψ := by
  let ψInv : K.spanCells A →ₗ[F] K.spanCells B :=
    { toFun := fun x ↦ ∑ τ : B,
        K.pairing m x.1 (φ.symm ⟨Finsupp.single τ.1 1, K.single_mem_spanCells τ.2 1⟩).1 •
          ⟨Finsupp.single τ.1 1, K.single_mem_spanCells τ.2 1⟩
      map_add' := fun x₁ x₂ ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  have hadjInv : ∀ (x : K.spanCells A) (y : K.spanCells B),
      K.pairing n (ψInv x).1 y.1 = K.pairing m x.1 (φ.symm y).1 := by
    intro x y
    have hy : y = ∑ τ : B, y.1 τ.1 • ⟨Finsupp.single τ.1 1, K.single_mem_spanCells τ.2 1⟩ := by
      apply Subtype.ext
      ext σ
      rw [Submodule.coe_sum, Finsupp.finsetSum_apply]
      by_cases hσ : σ ∈ B
      · symm
        rw [Finset.sum_eq_single ⟨σ, hσ⟩
          (fun τ _ hτ ↦ by
            have hne : σ ≠ τ.1 := fun heq ↦ hτ (Subtype.ext heq.symm)
            simp only [Submodule.coe_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
              Finsupp.single_eq_of_ne hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · have h0 : y.1 σ = 0 :=
          Finsupp.notMem_support_iff.mp fun h ↦ hσ ((K.mem_spanCells_iff _ _).mp y.2 h)
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        have hne : σ ≠ τ.1 := fun heq ↦ hσ (heq ▸ τ.2)
        simp only [Submodule.coe_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_of_ne hne]
    conv_rhs => rw [hy, map_sum, Submodule.coe_sum, map_sum]
    have hψx : ψInv x = ∑ τ : B,
        K.pairing m x.1 (φ.symm ⟨Finsupp.single τ.1 1, K.single_mem_spanCells τ.2 1⟩).1 •
          ⟨Finsupp.single τ.1 1, K.single_mem_spanCells τ.2 1⟩ := rfl
    rw [hψx, Submodule.coe_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, K.pairing_single_left,
      map_smul, Submodule.coe_smul, map_smul, smul_eq_mul, mul_comm]
  refine Function.bijective_iff_has_inverse.mpr ⟨ψInv, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [← sub_eq_zero]
    apply pairing_spanCells_eq_zero_of_forall
    intro y₀
    rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero,
      hadjInv (ψ y) y₀, hadj y (φ.symm y₀), φ.apply_symm_apply]
  · rw [← sub_eq_zero]
    apply pairing_spanCells_eq_zero_of_forall
    intro x₀
    rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero,
      hadj (ψInv x) x₀, hadjInv x (φ x₀), φ.symm_apply_apply]

/-- Bijectivity of the dual restricted boundary block on `K.dual` induced by `X : HDVF K`. -/
lemma bijective_dual_blockBoundary (X : HDVF K) (q : ℕ) :
    Function.Bijective
      (K.dual.blockBoundaryDeg q
        ((Finset.univ : Finset (K.dual.Cell (q + 1))).filter
          (fun e ↦ e.2 ∈ X.primary (K.dimBound - (q + 1))))
        ((Finset.univ : Finset (K.dual.Cell q)).filter
          (fun e ↦ e.2 ∈ X.secondary (K.dimBound - q)))) := by
  by_cases hq : q < K.dimBound
  · set m := K.dimBound - (q + 1)
    have hm1 : K.dimBound - q = m + 1 := by omega
    have hq1m : (q + 1) + m = K.dimBound := by omega
    have hqm1 : q + (m + 1) = K.dimBound := by omega
    let A_S : Finset (K.dual.Cell (q + 1)) :=
      (Finset.univ : Finset (K.dual.Cell (q + 1))).filter
        (fun e ↦ K.dualCellEquivOfAdd (q + 1) m hq1m e ∈ X.primary m)
    let A_P : Finset (K.dual.Cell q) :=
      (Finset.univ : Finset (K.dual.Cell q)).filter
        (fun e ↦ K.dualCellEquivOfAdd q (m + 1) hqm1 e ∈ X.secondary (m + 1))
    let eS : K.dual.spanCells A_S ≃ₗ[F] K.spanCells (X.primary m) :=
      spanCellsDualEquiv K (q + 1) m hq1m (X.primary m)
    let eP : K.dual.spanCells A_P ≃ₗ[F] K.spanCells (X.secondary (m + 1)) :=
      spanCellsDualEquiv K q (m + 1) hqm1 (X.secondary (m + 1))
    have heS : ((Finset.univ : Finset (K.dual.Cell (q + 1))).filter
        (fun e ↦ e.2 ∈ X.primary (K.dimBound - (q + 1)))) = A_S := by
      ext e
      simp only [A_S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_finset_eqRec_iff (show K.dimBound - (q + 1) = m by omega)
        X.primary e.2).symm
    have heP : ((Finset.univ : Finset (K.dual.Cell q)).filter
        (fun e ↦ e.2 ∈ X.secondary (K.dimBound - q))) = A_P := by
      ext e
      simp only [A_P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_finset_eqRec_iff hm1 X.secondary e.2).symm
    rw [heS, heP]
    let φ := LinearEquiv.ofBijective
      (K.blockBoundaryDeg m (X.secondary (m + 1)) (X.primary m))
      (X.bijective_blockBoundary m)
    let ψ : K.spanCells (X.primary m) →ₗ[F] K.spanCells (X.secondary (m + 1)) :=
      eP.toLinearMap.comp
        ((K.dual.blockBoundaryDeg q A_S A_P).comp eS.symm.toLinearMap)
    have hψ : Function.Bijective ψ := by
      refine bijective_transpose_of_linearEquiv φ ψ fun y x ↦ ?_
      have hψy : (ψ y).1 = (K.projCells (X.secondary (m + 1))
          (K.dualChainEquivOfAdd q (m + 1) hqm1
            (K.dual.boundary (q + 1)
              ((K.dualChainEquivOfAdd (q + 1) m hq1m).symm y.1)))).1 := by
        ext τ
        change K.dualChainEquivOfAdd q (m + 1) hqm1
          ((K.dual.projCells A_P
            (K.dual.boundary (q + 1)
              ((K.dualChainEquivOfAdd (q + 1) m hq1m).symm y.1))).1) τ = _
        rw [K.dualChainEquivOfAdd_apply, K.dual.coe_projCells_apply, K.coe_projCells_apply]
        have hiff : (K.dualCellEquivOfAdd q (m + 1) hqm1).symm τ ∈ A_P ↔
            τ ∈ X.secondary (m + 1) := by
          simp only [A_P, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        by_cases hτ : τ ∈ X.secondary (m + 1)
        · have hτA : (K.dualCellEquivOfAdd q (m + 1) hqm1).symm τ ∈ A_P := hiff.mpr hτ
          simp only [hτ, hτA, ↓reduceIte, K.dualChainEquivOfAdd_apply]
        · have hτA : (K.dualCellEquivOfAdd q (m + 1) hqm1).symm τ ∉ A_P :=
            fun h ↦ hτ (hiff.mp h)
          simp only [hτ, hτA, ↓reduceIte]
      have hφx : (φ x).1 = (K.projCells (X.primary m) (K.boundary (m + 1) x.1)).1 := rfl
      rw [hψy, pairing_projCells_left, K.dualChainEquivOfAdd_boundary q m hq1m,
        LinearEquiv.apply_symm_apply, K.pairing_coboundary, hφx, pairing_projCells_right]
    have hcomp : K.dual.blockBoundaryDeg q A_S A_P =
        eP.symm.toLinearMap.comp (ψ.comp eS.toLinearMap) := by
      apply LinearMap.ext
      intro u
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, eS.symm_apply_apply,
        eP.symm_apply_apply]
    rw [hcomp]
    exact eP.symm.bijective.comp (hψ.comp eS.bijective)
  · have hemptyS : IsEmpty (K.dual.Cell (q + 1)) := K.dual.isEmpty_cell_of_gt (by simp; omega)
    have hPempty : ((Finset.univ : Finset (K.dual.Cell q)).filter
        (fun e ↦ e.2 ∈ X.secondary (K.dimBound - q))) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rcases Nat.eq_or_lt_of_not_lt hq with rfl | hgt
      · let e' : K.dualCellType K.dimBound := e
        change e'.2 ∉ X.secondary (K.dimBound - K.dimBound)
        rw [← mem_finset_eqRec_iff (Nat.sub_self K.dimBound) X.secondary e'.2, X.secondary_zero]
        exact Finset.notMem_empty _
      · exact False.elim ((K.dual.isEmpty_cell_of_gt (by simp; omega)).false e)
    have hsubS : ∀ x : K.dual.spanCells ((Finset.univ : Finset (K.dual.Cell (q + 1))).filter
        (fun e ↦ e.2 ∈ X.primary (K.dimBound - (q + 1)))), x = 0 := fun x ↦ by
      apply Subtype.ext
      ext e
      exact False.elim (hemptyS.false e)
    have hsubP : ∀ y : K.dual.spanCells ((Finset.univ : Finset (K.dual.Cell q)).filter
        (fun e ↦ e.2 ∈ X.secondary (K.dimBound - q))), y = 0 := fun y ↦ by
      apply Subtype.ext
      have hy : (y : K.dual.Chain q) = 0 :=
        Finsupp.support_eq_empty.mp
          (Finset.subset_empty.mp (hPempty ▸ (K.dual.mem_spanCells_iff _ _).mp y.2))
      exact hy
    exact ⟨fun x₁ x₂ _ ↦ (hsubS x₁).trans (hsubS x₂).symm,
      fun y ↦ ⟨0, (hsubP _).trans (hsubP y).symm⟩⟩

/-- Dual HDVF `(S^*, P^*, C^*)` on `K.dual`, reversing degrees `q ↦ K.dimBound - q` and
exchanging primary and secondary cells. -/
@[expose]
def dual (X : HDVF K) : HDVF K.dual where
  primary q := (Finset.univ : Finset (K.dual.Cell q)).filter
    (fun e ↦ e.2 ∈ X.secondary (K.dimBound - q))
  secondary q := (Finset.univ : Finset (K.dual.Cell q)).filter
    (fun e ↦ e.2 ∈ X.primary (K.dimBound - q))
  critical q := (Finset.univ : Finset (K.dual.Cell q)).filter
    (fun e ↦ e.2 ∈ X.critical (K.dimBound - q))
  disjoint_ps q := Finset.disjoint_left.mpr fun e h1 h2 ↦
    Finset.disjoint_left.mp (X.disjoint_ps (K.dimBound - q))
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  disjoint_pc q := Finset.disjoint_left.mpr fun e h1 h2 ↦
    Finset.disjoint_left.mp (X.disjoint_sc (K.dimBound - q))
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  disjoint_sc q := Finset.disjoint_left.mpr fun e h1 h2 ↦
    Finset.disjoint_left.mp (X.disjoint_pc (K.dimBound - q))
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  union_eq_univ q := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hmem : e.2 ∈ X.primary (K.dimBound - q) ∪ X.secondary (K.dimBound - q) ∪
        X.critical (K.dimBound - q) := by
      rw [X.union_eq_univ]
      exact Finset.mem_univ e.2
    rcases Finset.mem_union.mp hmem with hps | hC
    · rcases Finset.mem_union.mp hps with hP | hS
      · exact Or.inl (Or.inr hP)
      · exact Or.inl (Or.inl hS)
    · exact Or.inr hC
  secondary_zero := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, Finset.notMem_empty,
      iff_false]
    rw [X.primary_dimBound]
    exact Finset.notMem_empty e.2
  bijective_blockBoundary := bijective_dual_blockBoundary X

@[simp]
lemma dual_primary (X : HDVF K) (q : ℕ) :
    X.dual.primary q = (Finset.univ : Finset (K.dual.Cell q)).filter
      (fun e ↦ e.2 ∈ X.secondary (K.dimBound - q)) := rfl

@[simp]
lemma dual_secondary (X : HDVF K) (q : ℕ) :
    X.dual.secondary q = (Finset.univ : Finset (K.dual.Cell q)).filter
      (fun e ↦ e.2 ∈ X.primary (K.dimBound - q)) := rfl

@[simp]
lemma dual_critical (X : HDVF K) (q : ℕ) :
    X.dual.critical q = (Finset.univ : Finset (K.dual.Cell q)).filter
      (fun e ↦ e.2 ∈ X.critical (K.dimBound - q)) := rfl

lemma dual_critical_card (X : HDVF K) {p : ℕ} (hp : p ≤ K.dimBound) :
    (X.dual.critical p).card = (X.critical (K.dimBound - p)).card := by
  refine Finset.card_bij (fun e _ ↦ e.2) (fun e he ↦ (Finset.mem_filter.mp he).2) ?_ ?_
  · intro e₁ _ e₂ _ heq
    exact (K.dualCellEquiv hp).injective heq
  · intro τ hτ
    exact ⟨⟨⟨K.dimBound - p, Nat.sub_add_cancel hp⟩, τ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, rfl⟩

/-- `X.dual` is perfect on `K.dual` iff `X` is perfect on `K`. -/
theorem dual_isPerfect (X : HDVF K) : X.dual.IsPerfect ↔ X.IsPerfect := by
  rw [X.dual.isPerfect_iff_bettiNumber_eq, X.isPerfect_iff_bettiNumber_eq]
  refine ⟨fun h q ↦ ?_, fun h p ↦ ?_⟩
  · by_cases hq : q ≤ K.dimBound
    · set p := K.dimBound - q
      have hp : p ≤ K.dimBound := Nat.sub_le _ _
      have hqp : K.dimBound - p = q := by omega
      have hbetti : K.bettiNumber q = K.dual.bettiNumber p := by
        rw [← K.coBettiNumber_eq_bettiNumber q, K.coBettiNumber_def,
          (K.cohomologyDualEquiv hq).finrank_eq]
        exact (K.dual.bettiNumber_def p).symm
      have hcard : (X.critical q).card = (X.dual.critical p).card := by
        rw [X.dual_critical_card hp, hqp]
      rw [hbetti, hcard]
      exact h p
    · have hempty : IsEmpty (K.Cell q) := K.isEmpty_cell_of_gt (by omega)
      have : Subsingleton (K.Homology q) := ⟨fun a b ↦ by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          induction b using Submodule.Quotient.induction_on with
          | H y =>
            have hx : x = 0 := Subtype.ext (by ext τ; exact False.elim (hempty.false τ))
            have hy : y = 0 := Subtype.ext (by ext τ; exact False.elim (hempty.false τ))
            rw [hx, hy]⟩
      have hbetti0 : K.bettiNumber q = 0 := by
        rw [K.bettiNumber_def]
        exact Module.finrank_zero_of_subsingleton
      have hcard0 : (X.critical q).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun τ _ ↦ hempty.false τ)
      rw [hbetti0, hcard0]
  · by_cases hp : p ≤ K.dimBound
    · set q := K.dimBound - p
      have hq : q ≤ K.dimBound := Nat.sub_le _ _
      have hqp : K.dimBound - q = p := by omega
      have hbetti : K.dual.bettiNumber p = K.bettiNumber q := by
        rw [← K.coBettiNumber_eq_bettiNumber q, K.coBettiNumber_def,
          (K.cohomologyDualEquiv hq).finrank_eq, hqp]
        exact K.dual.bettiNumber_def p
      rw [hbetti, X.dual_critical_card hp]
      exact h q
    · have hempty : IsEmpty (K.dual.Cell p) := K.dual.isEmpty_cell_of_gt (by simp; omega)
      have : Subsingleton (K.dual.Homology p) := ⟨fun a b ↦ by
        induction a using Submodule.Quotient.induction_on with
        | H x =>
          induction b using Submodule.Quotient.induction_on with
          | H y =>
            have hx : x = 0 := Subtype.ext (by ext e; exact False.elim (hempty.false e))
            have hy : y = 0 := Subtype.ext (by ext e; exact False.elim (hempty.false e))
            rw [hx, hy]⟩
      have hbetti0 : K.dual.bettiNumber p = 0 := by
        rw [K.dual.bettiNumber_def]
        exact Module.finrank_zero_of_subsingleton
      have hcard0 : (X.dual.critical p).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun e _ ↦ hempty.false e)
      rw [hbetti0, hcard0]

lemma dualChainEquivOfAdd_dual_generator (X : HDVF K) (hperf : X.IsPerfect)
    {q : ℕ} (hq : q ≤ K.dimBound) (γ : X.critical q) :
    K.dualChainEquivOfAdd (K.dimBound - q) q (Nat.sub_add_cancel hq)
        (X.dual.generator (K.dimBound - q)
          ⟨(K.dualCellEquivOfAdd (K.dimBound - q) q (Nat.sub_add_cancel hq)).symm γ.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_finset_eqRec_iff (show q = K.dimBound - (K.dimBound - q) by omega)
                X.critical γ.1 |>.mpr γ.2⟩⟩) =
      X.coGenerator q γ := by
  set p := K.dimBound - q
  have hpq : p + q = K.dimBound := Nat.sub_add_cancel hq
  let γ' : X.dual.critical p :=
    ⟨(K.dualCellEquivOfAdd p q hpq).symm γ.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_finset_eqRec_iff (show q = K.dimBound - p by omega)
          X.critical γ.1 |>.mpr γ.2⟩⟩
  set y := K.dualChainEquivOfAdd p q hpq (X.dual.generator p γ')
  have hperfDual : X.dual.IsPerfect := X.dual_isPerfect.mpr hperf
  have hyZ : y ∈ K.Cocycles q := by
    rw [← K.mem_dualCycles_iff_mem_cocycles p q hpq, LinearEquiv.symm_apply_apply,
      LinearMap.mem_ker, HDVF.generator_def, X.dual.boundary_gMap_eq, hperfDual p,
      LinearMap.zero_apply, map_zero]
  have hsubDual : X.dual.generator p γ' - Finsupp.single γ'.1 1 ∈
      K.dual.spanCells (X.dual.secondary p) := by
    rw [← X.dual.canonicalCycle_eq_generator]
    exact X.dual.canonicalCycle_sub_mem_secondary p (Finsupp.single γ'.1 1)
  have hyP : y - Finsupp.single γ.1 1 ∈ K.spanCells (X.primary q) := by
    rw [K.mem_spanCells_iff]
    intro τ hτ
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, K.dualChainEquivOfAdd_apply] at hτ
    have hsingle : (Finsupp.single γ.1 (1 : F)) τ =
        (Finsupp.single γ'.1 (1 : F)) ((K.dualCellEquivOfAdd p q hpq).symm τ) := by
      change (Finsupp.single γ.1 (1 : F)) τ =
        (Finsupp.single ((K.dualCellEquivOfAdd p q hpq).symm γ.1) (1 : F))
          ((K.dualCellEquivOfAdd p q hpq).symm τ)
      by_cases h : τ = γ.1
      · subst h
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hne : (K.dualCellEquivOfAdd p q hpq).symm τ ≠
            (K.dualCellEquivOfAdd p q hpq).symm γ.1 :=
          fun heq ↦ h ((K.dualCellEquivOfAdd p q hpq).symm.injective heq)
        rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne hne]
    rw [hsingle, ← Finsupp.sub_apply] at hτ
    have hmem := (K.dual.mem_spanCells_iff _ _).mp hsubDual (Finsupp.mem_support_iff.mpr hτ)
    have hfilt := (Finset.mem_filter.mp hmem).2
    exact (mem_finset_eqRec_iff (show q = K.dimBound - p by omega) X.primary τ).mp hfilt
  rw [X.eq_canonicalCocycle_of_isPerfect hperf q hyP hyZ, X.coGenerator_eq_canonicalCocycle]

end DualHDVF

/-! ### 3. Completion of an HDVF -/

section Completion

private def subcomplexChainProj (L : K.CellularSubcomplex) (q : ℕ) :
    K.Chain q →ₗ[F] (L.cellSet q →₀ F) where
  toFun y := Finsupp.onFinset (L.cellSet q).attach (fun τ ↦ y τ.1)
    (fun _ _ ↦ Finset.mem_attach _ _)
  map_add' y₁ y₂ := by
    ext ⟨τ, _⟩
    simp
  map_smul' c y := by
    ext ⟨τ, _⟩
    simp

@[simp]
private lemma subcomplexChainProj_apply (L : K.CellularSubcomplex) (q : ℕ)
    (y : K.Chain q) (τ : L.cellSet q) :
    subcomplexChainProj L q y τ = y τ.1 := by
  simp [subcomplexChainProj]

/-- Lift an HDVF `X` on a subcomplex `L : K.CellularSubcomplex` to an HDVF on `K` by keeping
`X.primary` and `X.secondary` and making all cells outside `L` critical. -/
def liftToSupercomplex (L : K.CellularSubcomplex) (X : L.toCellularComplex.HDVF) : HDVF K where
  primary q := (X.primary q).image Subtype.val
  secondary q := (X.secondary q).image Subtype.val
  critical q := Finset.univ \ ((X.primary q).image Subtype.val ∪ (X.secondary q).image Subtype.val)
  disjoint_ps q := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    rcases Finset.mem_image.mp ha with ⟨a, ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b, hb', heq⟩
    exact Finset.disjoint_left.mp (X.disjoint_ps q) ha' (Subtype.ext heq ▸ hb')
  disjoint_pc q := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  disjoint_sc q := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
  union_eq_univ q :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  secondary_zero := by
    have h0 : (X.secondary 0 : Finset (L.cellSet 0)) = (∅ : Finset (L.cellSet 0)) :=
      X.secondary_zero
    change Finset.image Subtype.val (X.secondary 0 : Finset (L.cellSet 0)) = ∅
    rw [h0]
    exact Finset.image_empty _
  bijective_blockBoundary q := by
    let S₀ : Finset (L.cellSet (q + 1)) := X.secondary (q + 1)
    let P₀ : Finset (L.cellSet q) := X.primary q
    let eS : L.toCellularComplex.spanCells (X.secondary (q + 1)) ≃ₗ[F]
        K.spanCells (S₀.image Subtype.val) :=
      { toFun := fun s ↦ ⟨L.chainIncl (q + 1) s.1, by
          let s' : L.cellSet (q + 1) →₀ F := s.1
          have hs' : s' ∈ L.toCellularComplex.spanCells S₀ := s.2
          change L.chainIncl (q + 1) s' ∈ K.spanCells (S₀.image Subtype.val)
          rw [K.mem_spanCells_iff]
          intro σ hσ
          rw [Finsupp.mem_support_iff, L.chainIncl_apply] at hσ
          split_ifs at hσ with hmem
          · exact Finset.mem_image.mpr ⟨⟨σ, hmem⟩,
              (L.toCellularComplex.mem_spanCells_iff _ _).mp hs'
                (Finsupp.mem_support_iff.mpr hσ), rfl⟩
          · exact absurd rfl hσ⟩
        invFun := fun s ↦ ⟨subcomplexChainProj L (q + 1) s.1, by
          let sp' : L.toCellularComplex.Chain (q + 1) := subcomplexChainProj L (q + 1) s.1
          change sp' ∈ L.toCellularComplex.spanCells (X.secondary (q + 1))
          rw [L.toCellularComplex.mem_spanCells_iff]
          intro σ hσ
          let σ' : L.cellSet (q + 1) := σ
          have hσ' : (subcomplexChainProj L (q + 1) s.1) σ' ≠ 0 := by
            rw [← Finsupp.mem_support_iff]
            exact hσ
          rw [subcomplexChainProj_apply] at hσ'
          rcases Finset.mem_image.mp ((K.mem_spanCells_iff _ _).mp s.2
            (Finsupp.mem_support_iff.mpr hσ')) with ⟨τ, hτ, heq⟩
          have hσS : σ' ∈ S₀ := Subtype.ext heq ▸ hτ
          exact hσS⟩
        left_inv := fun s ↦ by
          apply Subtype.ext
          ext σ
          let s' : L.cellSet (q + 1) →₀ F := s.1
          let σ' : L.cellSet (q + 1) := σ
          change subcomplexChainProj L (q + 1) (L.chainIncl (q + 1) s') σ' = s' σ'
          rw [subcomplexChainProj_apply, L.chainIncl_apply]
          simp [σ'.2]
        right_inv := fun s ↦ by
          apply Subtype.ext
          ext σ
          rw [L.chainIncl_apply]
          split_ifs with hmem
          · simp
          · symm
            exact Finsupp.notMem_support_iff.mp fun h ↦
              hmem (by
                rcases Finset.mem_image.mp ((K.mem_spanCells_iff _ _).mp s.2 h) with ⟨τ, _, rfl⟩
                exact τ.2)
        map_add' := fun s₁ s₂ ↦ by
          apply Subtype.ext
          exact map_add (L.chainIncl (q + 1)) s₁.1 s₂.1
        map_smul' := fun c s ↦ by
          apply Subtype.ext
          exact map_smul (L.chainIncl (q + 1)) c s.1 }
    let eP : L.toCellularComplex.spanCells (X.primary q) ≃ₗ[F]
        K.spanCells (P₀.image Subtype.val) :=
      { toFun := fun p ↦ ⟨L.chainIncl q p.1, by
          let p' : L.cellSet q →₀ F := p.1
          have hp' : p' ∈ L.toCellularComplex.spanCells P₀ := p.2
          change L.chainIncl q p' ∈ K.spanCells (P₀.image Subtype.val)
          rw [K.mem_spanCells_iff]
          intro τ hτ
          rw [Finsupp.mem_support_iff, L.chainIncl_apply] at hτ
          split_ifs at hτ with hmem
          · exact Finset.mem_image.mpr ⟨⟨τ, hmem⟩,
              (L.toCellularComplex.mem_spanCells_iff _ _).mp hp'
                (Finsupp.mem_support_iff.mpr hτ), rfl⟩
          · exact absurd rfl hτ⟩
        invFun := fun p ↦ ⟨subcomplexChainProj L q p.1, by
          let pp' : L.toCellularComplex.Chain q := subcomplexChainProj L q p.1
          change pp' ∈ L.toCellularComplex.spanCells (X.primary q)
          rw [L.toCellularComplex.mem_spanCells_iff]
          intro τ hτ
          let τ' : L.cellSet q := τ
          have hτ' : (subcomplexChainProj L q p.1) τ' ≠ 0 := by
            rw [← Finsupp.mem_support_iff]
            exact hτ
          rw [subcomplexChainProj_apply] at hτ'
          rcases Finset.mem_image.mp ((K.mem_spanCells_iff _ _).mp p.2
            (Finsupp.mem_support_iff.mpr hτ')) with ⟨σ, hσ, heq⟩
          have hτP : τ' ∈ P₀ := Subtype.ext heq ▸ hσ
          exact hτP⟩
        left_inv := fun p ↦ by
          apply Subtype.ext
          ext τ
          let p' : L.cellSet q →₀ F := p.1
          let τ' : L.cellSet q := τ
          change subcomplexChainProj L q (L.chainIncl q p') τ' = p' τ'
          rw [subcomplexChainProj_apply, L.chainIncl_apply]
          simp [τ'.2]
        right_inv := fun p ↦ by
          apply Subtype.ext
          ext τ
          rw [L.chainIncl_apply]
          split_ifs with hmem
          · simp
          · symm
            exact Finsupp.notMem_support_iff.mp fun h ↦
              hmem (by
                rcases Finset.mem_image.mp ((K.mem_spanCells_iff _ _).mp p.2 h) with ⟨σ, _, rfl⟩
                exact σ.2)
        map_add' := fun p₁ p₂ ↦ by
          apply Subtype.ext
          exact map_add (L.chainIncl q) p₁.1 p₂.1
        map_smul' := fun c p ↦ by
          apply Subtype.ext
          exact map_smul (L.chainIncl q) c p.1 }
    have hcomm : K.blockBoundaryDeg q (S₀.image Subtype.val) (P₀.image Subtype.val) =
        eP.toLinearMap.comp
          ((L.toCellularComplex.blockBoundaryDeg q (X.secondary (q + 1)) (X.primary q)).comp
            eS.symm.toLinearMap) := by
      apply LinearMap.ext
      intro s
      apply Subtype.ext
      ext τ
      have hs : (eS (eS.symm s)).1 = s.1 := congrArg Subtype.val (eS.apply_symm_apply s)
      let es' : L.cellSet (q + 1) →₀ F := (eS.symm s).1
      let lhs := (K.projCells (P₀.image Subtype.val) (K.boundary (q + 1) s.1)).1 τ
      let projP : L.cellSet q →₀ F :=
        (L.toCellularComplex.projCells (X.primary q)
          (L.toCellularComplex.boundary (q + 1) (eS.symm s).1)).1
      change lhs = (L.chainIncl q projP) τ
      dsimp only [lhs]
      rw [K.coe_projCells_apply, L.chainIncl_apply]
      by_cases h1 : τ ∈ P₀.image Subtype.val
      · simp only [h1, ↓reduceIte]
        rcases Finset.mem_image.mp h1 with ⟨⟨σ, hσL⟩, hσP, rfl⟩
        simp only [hσL, ↓reduceDIte]
        have hprojP : projP ⟨σ, hσL⟩ = L.restrictedBoundary (q + 1) es' ⟨σ, hσL⟩ := by
          let σ₀ : L.toCellularComplex.Cell q := ⟨σ, hσL⟩
          change (L.toCellularComplex.projCells (X.primary q)
            (L.toCellularComplex.boundary (q + 1) (eS.symm s).1)).1 σ₀ = _
          rw [L.toCellularComplex.coe_projCells_apply]
          have hσP' : σ₀ ∈ X.primary q := hσP
          simp only [hσP', ↓reduceIte]
          rfl
        rw [hprojP]
        have hbd : K.boundary (q + 1) (L.chainIncl (q + 1) es') =
            L.chainIncl q (L.restrictedBoundary (q + 1) es') :=
          (L.chainIncl_comp_restrictedBoundary (q + 1) es').symm
        have hs' : L.chainIncl (q + 1) es' = s.1 := hs
        rw [hs'] at hbd
        have hτbd := congrArg (fun f : K.Chain q ↦ f σ) hbd
        simpa [L.chainIncl_apply, hσL] using hτbd
      · simp only [h1, ↓reduceIte]
        by_cases h2 : τ ∈ L.cellSet q
        · have h3 : (⟨τ, h2⟩ : L.toCellularComplex.Cell q) ∉ X.primary q :=
            fun hmem ↦ h1 (Finset.mem_image.mpr ⟨⟨τ, h2⟩, hmem, rfl⟩)
          simp only [h2, ↓reduceDIte]
          have hproj0 : projP ⟨τ, h2⟩ = 0 := by
            let τ₀ : L.toCellularComplex.Cell q := ⟨τ, h2⟩
            change (L.toCellularComplex.projCells (X.primary q)
              (L.toCellularComplex.boundary (q + 1) (eS.symm s).1)).1 τ₀ = 0
            rw [L.toCellularComplex.coe_projCells_apply]
            have h3' : τ₀ ∉ X.primary q := h3
            simp only [h3', ↓reduceIte]
          exact hproj0.symm
        · simp only [h2, ↓reduceDIte]
    rw [hcomm]
    exact eP.bijective.comp ((X.bijective_blockBoundary q).comp eS.symm.bijective)

@[simp]
lemma liftToSupercomplex_primary (L : K.CellularSubcomplex) (X : L.toCellularComplex.HDVF)
    (q : ℕ) :
    (liftToSupercomplex L X).primary q = (X.primary q).image Subtype.val := by rfl

@[simp]
lemma liftToSupercomplex_secondary (L : K.CellularSubcomplex) (X : L.toCellularComplex.HDVF)
    (q : ℕ) :
    (liftToSupercomplex L X).secondary q = (X.secondary q).image Subtype.val := by rfl

@[simp]
lemma liftToSupercomplex_critical (L : K.CellularSubcomplex) (X : L.toCellularComplex.HDVF)
    (q : ℕ) :
    (liftToSupercomplex L X).critical q =
      Finset.univ \ ((X.primary q).image Subtype.val ∪ (X.secondary q).image Subtype.val) := by rfl

private def insertCell {K : CellularComplex F} (q : ℕ) (τ : K.Cell q)
    (A : ∀ m, Finset (K.Cell m)) (m : ℕ) : Finset (K.Cell m) :=
  if h : m = q then h ▸ insert τ (A q) else A m

@[simp]
private lemma insertCell_self {K : CellularComplex F} (q : ℕ) (τ : K.Cell q)
    (A : ∀ m, Finset (K.Cell m)) :
    insertCell q τ A q = insert τ (A q) := by
  simp [insertCell]

@[simp]
private lemma insertCell_ne {K : CellularComplex F} {q m : ℕ} (hmq : m ≠ q) (τ : K.Cell q)
    (A : ∀ k, Finset (K.Cell k)) :
    insertCell q τ A m = A m := by
  simp [insertCell, hmq]

private lemma exists_perfect_of_hdvf_aux : ∀ (n : ℕ) (X₀ : HDVF K),
    (∑ q ∈ Finset.range (K.dimBound + 1), (X₀.critical q).card) ≤ n →
    ∃ X' : HDVF K, X'.IsPerfect ∧
      (∀ q, X₀.primary q ⊆ X'.primary q) ∧ (∀ q, X₀.secondary q ⊆ X'.secondary q)
  | n, X₀, hn => by
    by_cases hperf : X₀.IsPerfect
    · exact ⟨X₀, hperf, fun _ ↦ Finset.Subset.rfl, fun _ ↦ Finset.Subset.rfl⟩
    · simp only [IsPerfect, not_forall] at hperf
      rcases hperf with ⟨q, hq⟩
      have hqpos : q ≠ 0 := by
        rintro rfl
        apply hq
        apply LinearMap.ext
        intro c
        rw [X₀.reducedBoundary_def, LinearMap.comp_apply, LinearMap.comp_apply, K.boundary_zero,
          LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
      obtain ⟨q', hqq'⟩ := Nat.exists_eq_add_one_of_ne_zero hqpos
      subst hqq'
      have hqle : q' + 1 ≤ K.dimBound := by
        by_contra hgt
        apply hq
        apply LinearMap.ext
        intro c
        have hempty : IsEmpty (K.Cell (q' + 1)) := K.isEmpty_cell_of_gt (by omega)
        have hc0 : c = 0 := Subtype.ext (by ext σ; exact False.elim (hempty.false σ))
        rw [hc0, map_zero, LinearMap.zero_apply]
      have hex : ∃ (σ : X₀.critical (q' + 1)) (π : X₀.critical q'),
          (X₀.reducedBoundary (q' + 1)
            (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1))).1 π.1 ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hq
        apply LinearMap.ext
        intro c
        have hc : c = ∑ σ : X₀.critical (q' + 1),
            ((X₀.criticalChainEquiv (q' + 1)).symm c) σ •
              X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1) := by
          apply (X₀.criticalChainEquiv (q' + 1)).symm.injective
          rw [map_sum]
          simp only [map_smul, LinearEquiv.symm_apply_apply]
          refine (Finsupp.univ_sum_single ((X₀.criticalChainEquiv (q' + 1)).symm c)).symm.trans
            (Finset.sum_congr rfl fun σ _ ↦ ?_)
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hc, map_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        rw [map_smul]
        have hzero : X₀.reducedBoundary (q' + 1)
            (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1)) = 0 := by
          apply Subtype.ext
          ext τ
          rw [Submodule.coe_zero, Finsupp.zero_apply]
          by_cases hτ : τ ∈ X₀.critical q'
          · exact hno σ ⟨τ, hτ⟩
          · exact Finsupp.notMem_support_iff.mp fun h ↦
              hτ ((K.mem_spanCells_iff _ _).mp
                (X₀.reducedBoundary (q' + 1) _).2 h)
        rw [hzero, smul_zero]
      rcases hex with ⟨σ, π, ha⟩
      set a : F :=
        (X₀.reducedBoundary (q' + 1) (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1))).1 π.1
      have hπP : π.1 ∉ X₀.primary q' :=
        fun h ↦ Finset.disjoint_left.mp (X₀.disjoint_pc q') h π.2
      have hπS : π.1 ∉ X₀.secondary q' :=
        fun h ↦ Finset.disjoint_left.mp (X₀.disjoint_sc q') h π.2
      have hσP : σ.1 ∉ X₀.primary (q' + 1) :=
        fun h ↦ Finset.disjoint_left.mp (X₀.disjoint_pc (q' + 1)) h σ.2
      have hσS : σ.1 ∉ X₀.secondary (q' + 1) :=
        fun h ↦ Finset.disjoint_left.mp (X₀.disjoint_sc (q' + 1)) h σ.2
      let P₁ : ∀ m, Finset (K.Cell m) := insertCell q' π.1 X₀.primary
      let S₁ : ∀ m, Finset (K.Cell m) := insertCell (q' + 1) σ.1 X₀.secondary
      let C₁ : ∀ m, Finset (K.Cell m) := fun m ↦ Finset.univ \ (P₁ m ∪ S₁ m)
      have hdisj₁ : ∀ m, Disjoint (P₁ m) (S₁ m) := by
        intro m
        rw [Finset.disjoint_left]
        intro τ hP hS
        rcases eq_or_ne q' m with rfl | hmq
        · have hne : (q' : ℕ) ≠ q' + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
          dsimp only [P₁, S₁] at hP hS
          simp only [insertCell_self, insertCell_ne hne, Finset.mem_insert] at hP hS
          rcases hP with rfl | hP₀
          · exact hπS hS
          · exact Finset.disjoint_left.mp (X₀.disjoint_ps q') hP₀ hS
        · rcases eq_or_ne (q' + 1) m with rfl | hmq1
          · dsimp only [P₁, S₁] at hP hS
            simp only [insertCell_ne hmq.symm, insertCell_self, Finset.mem_insert] at hP hS
            rcases hS with rfl | hS₀
            · exact hσP hP
            · exact Finset.disjoint_left.mp (X₀.disjoint_ps (q' + 1)) hP hS₀
          · dsimp only [P₁, S₁] at hP hS
            rw [insertCell_ne hmq.symm] at hP
            rw [insertCell_ne hmq1.symm] at hS
            exact Finset.disjoint_left.mp (X₀.disjoint_ps m) hP hS
      let X₁ : HDVF K :=
        { primary := P₁
          secondary := S₁
          critical := C₁
          disjoint_ps := hdisj₁
          disjoint_pc := fun m ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
          disjoint_sc := fun m ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
          union_eq_univ := fun m ↦ Finset.union_sdiff_of_subset (Finset.subset_univ _)
          secondary_zero := by
            have hne : (0 : ℕ) ≠ q' + 1 := (Nat.succ_ne_zero q').symm
            dsimp only [S₁]
            rw [insertCell_ne hne]
            exact X₀.secondary_zero
          bijective_blockBoundary := fun m ↦ by
            rcases eq_or_ne q' m with rfl | hmq
            · have hS₁self : S₁ (q' + 1) = insert σ.1 (X₀.secondary (q' + 1)) :=
                insertCell_self (q' + 1) σ.1 X₀.secondary
              have hP₁self : P₁ q' = insert π.1 (X₀.primary q') :=
                insertCell_self q' π.1 X₀.primary
              rw [hS₁self, hP₁self]
              let φ₀ := LinearEquiv.ofBijective
                (K.blockBoundaryDeg q' (X₀.secondary (q' + 1)) (X₀.primary q'))
                (X₀.bijective_blockBoundary q')
              have huMem : X₀.gMap (q' + 1) (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1)) ∈
                  K.spanCells (insert σ.1 (X₀.secondary (q' + 1))) := by
                rw [X₀.gMap_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                  K.coe_inclCells_apply, X₀.criticalChainEquiv_single, shiftedHomotopy_succ]
                refine Submodule.sub_mem _
                  (K.single_mem_spanCells (Finset.mem_insert_self _ _) 1) ?_
                exact K.spanCells_mono (Finset.subset_insert _ _) (X₀.hMap_mem_spanCells q' _)
              let u : K.spanCells (insert σ.1 (X₀.secondary (q' + 1))) :=
                ⟨X₀.gMap (q' + 1) (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1)), huMem⟩
              have huP : K.projCells (X₀.primary q') (K.boundaryStep q' u.1) = 0 := by
                rw [K.boundaryStep_eq]
                exact X₀.projCells_P_boundary_gMap (q' + 1) _
              have huπ : (K.boundary (q' + 1) u.1) π.1 = a := by
                have hπC : π.1 ∈ X₀.critical ((q' + 1) - 1) := π.2
                change (K.boundary (q' + 1) (X₀.gMap (q' + 1)
                  (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1)))) π.1 =
                  (X₀.reducedBoundary (q' + 1)
                    (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1))).1 π.1
                rw [X₀.reducedBoundary_def, LinearMap.comp_apply, LinearMap.comp_apply,
                  K.coe_projCells_apply]
                simp only [hπC, ↓reduceIte]
              have huImg : K.blockBoundaryDeg q' (insert σ.1 (X₀.secondary (q' + 1)))
                  (insert π.1 (X₀.primary q')) u =
                  ⟨a • Finsupp.single π.1 1,
                    Submodule.smul_mem _ _
                      (K.single_mem_spanCells (Finset.mem_insert_self _ _) 1)⟩ := by
                apply Subtype.ext
                ext τ
                rw [K.coe_blockBoundaryDeg_apply, K.coe_projCells_apply]
                split_ifs with hτ
                · rcases Finset.mem_insert.mp hτ with rfl | hτP
                  · rw [huπ]
                    simp
                  · have hneπ : τ ≠ π.1 := fun heq ↦ hπP (heq ▸ hτP)
                    have h0 : (K.boundary (q' + 1) u.1) τ = 0 := by
                      have h := congrArg (fun v : K.spanCells (X₀.primary q') ↦ v.1 τ) huP
                      simpa [K.coe_projCells_apply, hτP, K.boundaryStep_eq] using h
                    rw [h0]
                    simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hneπ]
                · have hneπ : τ ≠ π.1 := fun heq ↦ hτ (heq ▸ Finset.mem_insert_self _ _)
                  simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hneπ]
              let liftS : K.spanCells (X₀.secondary (q' + 1)) →ₗ[F]
                  K.spanCells (insert σ.1 (X₀.secondary (q' + 1))) :=
                { toFun := fun s ↦
                    ⟨s.1 - (K.boundaryStep q' s.1 π.1 * a⁻¹) • u.1,
                      Submodule.sub_mem _
                        (K.spanCells_mono (Finset.subset_insert _ _) s.2)
                        (Submodule.smul_mem _ _ u.2)⟩
                  map_add' := fun s₁ s₂ ↦ by
                    apply Subtype.ext
                    simp only [Submodule.coe_add, map_add, Finsupp.coe_add, Pi.add_apply,
                      add_mul, add_smul]
                    abel
                  map_smul' := fun c s ↦ by
                    apply Subtype.ext
                    simp only [Submodule.coe_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply,
                      smul_eq_mul, mul_assoc, smul_smul, smul_sub, RingHom.id_apply] }
              have hliftS : ∀ s : K.spanCells (X₀.secondary (q' + 1)),
                  (K.blockBoundaryDeg q' (insert σ.1 (X₀.secondary (q' + 1)))
                    (insert π.1 (X₀.primary q')) (liftS s) : K.Chain q') = (φ₀ s : K.Chain q') := by
                intro s
                ext τ
                change (K.projCells (insert π.1 (X₀.primary q'))
                  (K.boundaryStep q' (s.1 - (K.boundaryStep q' s.1 π.1 * a⁻¹) • u.1))).1 τ =
                  (K.projCells (X₀.primary q') (K.boundaryStep q' s.1)).1 τ
                rw [map_sub, map_smul, map_sub, map_smul]
                have hprojU : (K.projCells (insert π.1 (X₀.primary q')) (K.boundaryStep q' u.1)).1 =
                    a • Finsupp.single π.1 1 := congrArg Subtype.val huImg
                rw [Submodule.coe_sub, Submodule.coe_smul, hprojU, Finsupp.coe_sub,
                  Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                  K.coe_projCells_apply, K.coe_projCells_apply]
                split_ifs with h1 h2 h2
                · have hneπ : τ ≠ π.1 := fun heq ↦ hπP (heq ▸ h2)
                  simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hneπ]
                · rcases Finset.mem_insert.mp h1 with rfl | h1P
                  · simp [ha]
                  · exact absurd h1P h2
                · exact absurd (Finset.mem_insert_of_mem h2) h1
                · have hneπ : τ ≠ π.1 := fun heq ↦ h1 (heq ▸ Finset.mem_insert_self _ _)
                  simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hneπ]
              let ψ₁ : K.spanCells (insert π.1 (X₀.primary q')) →ₗ[F]
                  K.spanCells (insert σ.1 (X₀.secondary (q' + 1))) :=
                { toFun := fun v ↦
                    liftS (φ₀.symm (K.projCells (X₀.primary q') v.1)) +
                      (v.1 π.1 * a⁻¹) • u
                  map_add' := fun v₁ v₂ ↦ by
                    simp only [Submodule.coe_add, map_add, Finsupp.coe_add, Pi.add_apply,
                      add_mul, add_smul]
                    abel
                  map_smul' := fun c v ↦ by
                    simp only [Submodule.coe_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply,
                      smul_eq_mul, mul_assoc, smul_smul, smul_add, RingHom.id_apply] }
              refine Function.bijective_iff_has_inverse.mpr ⟨ψ₁, fun w ↦ ?_, fun v ↦ ?_⟩
              · have huσ : (u.1 : K.Chain (q' + 1)) σ.1 = 1 := by
                  change (X₀.gMap (q' + 1)
                    (X₀.criticalChainEquiv (q' + 1) (Finsupp.single σ 1))) σ.1 = 1
                  rw [X₀.gMap_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                    K.coe_inclCells_apply, X₀.criticalChainEquiv_single, shiftedHomotopy_succ,
                    Finsupp.sub_apply]
                  change Finsupp.single σ.1 (1 : F) σ.1 -
                    (X₀.hMap q' (K.boundary (q' + 1) (Finsupp.single σ.1 1))) σ.1 = 1
                  rw [Finsupp.single_eq_same]
                  have h0 : (X₀.hMap q' (K.boundary (q' + 1) (Finsupp.single σ.1 1))) σ.1 = 0 :=
                    Finsupp.notMem_support_iff.mp fun h ↦
                      hσS ((K.mem_spanCells_iff _ _).mp (X₀.hMap_mem_spanCells q' _) h)
                  rw [h0, sub_zero]
                have hsMem : w.1 - w.1 σ.1 • u.1 ∈ K.spanCells (X₀.secondary (q' + 1)) := by
                  rw [K.mem_spanCells_iff]
                  intro τ hτ
                  by_cases hτσ : τ = σ.1
                  · subst hτσ
                    exfalso
                    apply Finsupp.mem_support_iff.mp hτ
                    simp [huσ]
                  · have hsub := Finset.mem_union.mp (Finsupp.support_sub hτ)
                    rcases hsub with h1 | h2
                    · exact Finset.mem_of_mem_insert_of_ne
                        ((K.mem_spanCells_iff _ _).mp w.2 h1) hτσ
                    · exact Finset.mem_of_mem_insert_of_ne
                        ((K.mem_spanCells_iff _ _).mp u.2 (Finsupp.support_smul h2)) hτσ
                let s : K.spanCells (X₀.secondary (q' + 1)) := ⟨w.1 - w.1 σ.1 • u.1, hsMem⟩
                let s' : K.spanCells (insert σ.1 (X₀.secondary (q' + 1))) :=
                  ⟨s.1, K.spanCells_mono (Finset.subset_insert _ _) s.2⟩
                have hwDecomp : w = s' + w.1 σ.1 • u := by
                  apply Subtype.ext
                  simp [s', s]
                rw [hwDecomp, map_add, map_add, map_smul, map_smul]
                have hψs : ψ₁ (K.blockBoundaryDeg q' (insert σ.1 (X₀.secondary (q' + 1)))
                    (insert π.1 (X₀.primary q')) s') = s' := by
                  dsimp only [ψ₁, LinearMap.coe_mk, AddHom.coe_mk]
                  have hPeq : K.projCells (X₀.primary q')
                      ((K.blockBoundaryDeg q' (insert σ.1 (X₀.secondary (q' + 1)))
                        (insert π.1 (X₀.primary q')) s').1) = φ₀ s := by
                    apply Subtype.ext
                    ext τ
                    change (K.projCells (X₀.primary q')
                      ((K.blockBoundaryDeg q' (insert σ.1 (X₀.secondary (q' + 1)))
                        (insert π.1 (X₀.primary q')) s').1)).1 τ =
                      (K.blockBoundaryDeg q' (X₀.secondary (q' + 1)) (X₀.primary q') s).1 τ
                    rw [K.coe_projCells_apply, K.coe_blockBoundaryDeg_apply, K.coe_projCells_apply,
                      K.coe_blockBoundaryDeg_apply, K.coe_projCells_apply]
                    by_cases h1 : τ ∈ X₀.primary q'
                    · have hmem1 : τ ∈ insert π.1 (X₀.primary q') := Finset.mem_insert_of_mem h1
                      simp only [h1, hmem1, ↓reduceIte]
                      rfl
                    · simp only [h1, ↓reduceIte]
                  have hπeq : ((K.blockBoundaryDeg q' (insert σ.1 (X₀.secondary (q' + 1)))
                      (insert π.1 (X₀.primary q')) s').1) π.1 = K.boundaryStep q' s.1 π.1 := by
                    have hmemπ : π.1 ∈ insert π.1 (X₀.primary q') := Finset.mem_insert_self _ _
                    rw [K.coe_blockBoundaryDeg_apply, K.coe_projCells_apply]
                    simp only [hmemπ, ↓reduceIte]
                    rfl
                  rw [hPeq, φ₀.symm_apply_apply, hπeq]
                  apply Subtype.ext
                  simp [liftS, s']
                have hψu : ψ₁ (K.blockBoundaryDeg q' (insert σ.1 (X₀.secondary (q' + 1)))
                    (insert π.1 (X₀.primary q')) u) = u := by
                  rw [huImg]
                  dsimp only [ψ₁, LinearMap.coe_mk, AddHom.coe_mk]
                  have hP0 : K.projCells (X₀.primary q') (a • Finsupp.single π.1 (1 : F)) = 0 := by
                    apply Subtype.ext
                    ext τ
                    rw [K.coe_projCells_apply, Submodule.coe_zero, Finsupp.zero_apply]
                    split_ifs with hτ
                    · have hne : τ ≠ π.1 := fun heq ↦ hπP (heq ▸ hτ)
                      simp [Finsupp.smul_single, Finsupp.single_eq_of_ne hne]
                    · rfl
                  rw [hP0, map_zero, map_zero, zero_add]
                  apply Subtype.ext
                  simp [ha]
                rw [hψs, hψu]
              · dsimp only [ψ₁, LinearMap.coe_mk, AddHom.coe_mk]
                rw [map_add, map_smul]
                apply Subtype.ext
                rw [Submodule.coe_add, Submodule.coe_smul,
                  hliftS (φ₀.symm (K.projCells (X₀.primary q') v.1)),
                  congrArg Subtype.val (φ₀.apply_symm_apply _),
                  congrArg Subtype.val huImg]
                ext τ
                simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, K.coe_projCells_apply]
                split_ifs with h1
                · have hne : τ ≠ π.1 := fun heq ↦ hπP (heq ▸ h1)
                  simp [Finsupp.single_eq_of_ne hne]
                · have hmem := (K.mem_spanCells_iff _ _).mp v.2
                  by_cases h2 : τ ∈ insert π.1 (X₀.primary q')
                  · rcases Finset.mem_insert.mp h2 with rfl | h2P
                    · simp [ha]
                    · exact absurd h2P h1
                  · have h0 : v.1 τ = 0 :=
                      Finsupp.notMem_support_iff.mp fun h ↦ h2 (hmem h)
                    have hne : τ ≠ π.1 := fun heq ↦ h2 (heq ▸ Finset.mem_insert_self _ _)
                    simp [h0, Finsupp.single_eq_of_ne hne]
            · have hmq1 : m + 1 ≠ q' + 1 := fun heq ↦ hmq (Nat.succ.inj heq).symm
              have hS₁ne : S₁ (m + 1) = X₀.secondary (m + 1) :=
                insertCell_ne hmq1 σ.1 X₀.secondary
              have hP₁ne : P₁ m = X₀.primary m :=
                insertCell_ne hmq.symm π.1 X₀.primary
              rw [hS₁ne, hP₁ne]
              exact X₀.bijective_blockBoundary m }
      have hC0 : ∀ m, X₀.critical m = Finset.univ \ (X₀.primary m ∪ X₀.secondary m) := fun m ↦ by
        ext τ
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
        have hu := Finset.mem_union.mp (X₀.union_eq_univ m ▸ Finset.mem_univ τ)
        constructor
        · intro hC
          rintro (hP | hS)
          · exact Finset.disjoint_left.mp (X₀.disjoint_pc m) hP hC
          · exact Finset.disjoint_left.mp (X₀.disjoint_sc m) hS hC
        · intro hnot
          rcases hu with hPS | hC
          · rcases Finset.mem_union.mp hPS with hP | hS
            · exact absurd (Or.inl hP) hnot
            · exact absurd (Or.inr hS) hnot
          · exact hC
      have hcard_q' : (X₁.critical q').card + 1 = (X₀.critical q').card := by
        have hdisjP : Disjoint (insert π.1 (X₀.primary q')) (X₀.secondary q') :=
          Finset.disjoint_insert_left.mpr ⟨hπS, X₀.disjoint_ps q'⟩
        have hdisjP0 : Disjoint (X₀.primary q') (X₀.secondary q') := X₀.disjoint_ps q'
        have hsub1 : insert π.1 (X₀.primary q') ∪ X₀.secondary q' ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsub0 : X₀.primary q' ∪ X₀.secondary q' ⊆ Finset.univ := Finset.subset_univ _
        have hle1 : (insert π.1 (X₀.primary q') ∪ X₀.secondary q').card ≤
            (Finset.univ : Finset (K.Cell q')).card := Finset.card_le_univ _
        have h1 : (Finset.univ \ (insert π.1 (X₀.primary q') ∪ X₀.secondary q')).card =
            (Finset.univ : Finset (K.Cell q')).card -
              (insert π.1 (X₀.primary q') ∪ X₀.secondary q').card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
        have h0 : (Finset.univ \ (X₀.primary q' ∪ X₀.secondary q')).card =
            (Finset.univ : Finset (K.Cell q')).card -
              (X₀.primary q' ∪ X₀.secondary q').card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub0]
        rw [Finset.card_union_of_disjoint hdisjP, Finset.card_insert_of_notMem hπP] at h1 hle1
        rw [Finset.card_union_of_disjoint hdisjP0] at h0
        have hne : (q' : ℕ) ≠ q' + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
        have hcardC0 : (X₀.critical q').card =
            (Finset.univ \ (X₀.primary q' ∪ X₀.secondary q')).card :=
          congrArg Finset.card (hC0 q')
        change (Finset.univ \ (P₁ q' ∪ S₁ q')).card + 1 = (X₀.critical q').card
        dsimp only [P₁, S₁]
        simp only [insertCell_self, insertCell_ne hne]
        omega
      have hcard_q1 : (X₁.critical (q' + 1)).card + 1 = (X₀.critical (q' + 1)).card := by
        have hne : q' + 1 ≠ q' := (Nat.ne_of_lt (Nat.lt_succ_self _)).symm
        have hdisj1 : Disjoint (X₀.primary (q' + 1)) (insert σ.1 (X₀.secondary (q' + 1))) :=
          Finset.disjoint_insert_right.mpr ⟨hσP, X₀.disjoint_ps (q' + 1)⟩
        have hdisj0 : Disjoint (X₀.primary (q' + 1)) (X₀.secondary (q' + 1)) :=
          X₀.disjoint_ps (q' + 1)
        have hsub1 : X₀.primary (q' + 1) ∪ insert σ.1 (X₀.secondary (q' + 1)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsub0 : X₀.primary (q' + 1) ∪ X₀.secondary (q' + 1) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle1 : (X₀.primary (q' + 1) ∪ insert σ.1 (X₀.secondary (q' + 1))).card ≤
            (Finset.univ : Finset (K.Cell (q' + 1))).card := Finset.card_le_univ _
        have h1 : (Finset.univ \ (X₀.primary (q' + 1) ∪ insert σ.1 (X₀.secondary (q' + 1)))).card =
            (Finset.univ : Finset (K.Cell (q' + 1))).card -
              (X₀.primary (q' + 1) ∪ insert σ.1 (X₀.secondary (q' + 1))).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]
        have h0 : (Finset.univ \ (X₀.primary (q' + 1) ∪ X₀.secondary (q' + 1))).card =
            (Finset.univ : Finset (K.Cell (q' + 1))).card -
              (X₀.primary (q' + 1) ∪ X₀.secondary (q' + 1)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub0]
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hσS] at h1 hle1
        rw [Finset.card_union_of_disjoint hdisj0] at h0
        have hcardC0 : (X₀.critical (q' + 1)).card =
            (Finset.univ \ (X₀.primary (q' + 1) ∪ X₀.secondary (q' + 1))).card :=
          congrArg Finset.card (hC0 (q' + 1))
        change (Finset.univ \ (P₁ (q' + 1) ∪ S₁ (q' + 1))).card + 1 = (X₀.critical (q' + 1)).card
        dsimp only [P₁, S₁]
        simp only [insertCell_ne hne, insertCell_self]
        omega
      have hcard_other : ∀ m, m ≠ q' → m ≠ q' + 1 →
          (X₁.critical m).card = (X₀.critical m).card := by
        intro m h1 h2
        change (Finset.univ \ (P₁ m ∪ S₁ m)).card = (X₀.critical m).card
        dsimp only [P₁, S₁]
        simp only [insertCell_ne h1, insertCell_ne h2]
        exact (congrArg Finset.card (hC0 m)).symm
      have hmem_q' : q' ∈ Finset.range (K.dimBound + 1) := Finset.mem_range.mpr (by omega)
      have hmem_q1 : q' + 1 ∈ Finset.range (K.dimBound + 1) := Finset.mem_range.mpr (by omega)
      have hne : q' ≠ q' + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hsplit1 : (∑ m ∈ Finset.range (K.dimBound + 1), (X₁.critical m).card) =
          (X₁.critical q').card + (X₁.critical (q' + 1)).card +
            ∑ m ∈ (Finset.range (K.dimBound + 1)).erase q' |>.erase (q' + 1),
              (X₁.critical m).card := by
        rw [← Finset.add_sum_erase _ _ hmem_q',
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hmem_q1⟩)]
        omega
      have hsplit0 : (∑ m ∈ Finset.range (K.dimBound + 1), (X₀.critical m).card) =
          (X₀.critical q').card + (X₀.critical (q' + 1)).card +
            ∑ m ∈ (Finset.range (K.dimBound + 1)).erase q' |>.erase (q' + 1),
              (X₀.critical m).card := by
        rw [← Finset.add_sum_erase _ _ hmem_q',
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hmem_q1⟩)]
        omega
      have hsum_eq :
          (∑ m ∈ (Finset.range (K.dimBound + 1)).erase q' |>.erase (q' + 1),
            (X₁.critical m).card) =
          (∑ m ∈ (Finset.range (K.dimBound + 1)).erase q' |>.erase (q' + 1),
            (X₀.critical m).card) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : m ≠ q' + 1 := (Finset.mem_erase.mp hm).1
        have hm0 : m ≠ q' := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        exact hcard_other m hm0 hm1
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by omega)
      have hn1 : (∑ m ∈ Finset.range (K.dimBound + 1), (X₁.critical m).card) ≤ n' := by
        omega
      obtain ⟨X', hperf', hP', hS'⟩ := exists_perfect_of_hdvf_aux n' X₁ hn1
      refine ⟨X', hperf', fun m ↦ ?_, fun m ↦ ?_⟩
      · refine Finset.Subset.trans ?_ (hP' m)
        rcases eq_or_ne q' m with rfl | hmq
        · change X₀.primary q' ⊆ P₁ q'
          dsimp only [P₁]
          rw [insertCell_self]
          exact Finset.subset_insert _ _
        · change X₀.primary m ⊆ P₁ m
          dsimp only [P₁]
          rw [insertCell_ne hmq.symm]
      · refine Finset.Subset.trans ?_ (hS' m)
        rcases eq_or_ne (q' + 1) m with rfl | hmq1
        · change X₀.secondary (q' + 1) ⊆ S₁ (q' + 1)
          dsimp only [S₁]
          rw [insertCell_self]
          exact Finset.subset_insert _ _
        · change X₀.secondary m ⊆ S₁ m
          dsimp only [S₁]
          rw [insertCell_ne hmq1.symm]

/-- Every HDVF `X₀` on `K` admits a perfect completion `X'` with `X₀.primary q ⊆ X'.primary q`
and `X₀.secondary q ⊆ X'.secondary q` in every degree `q`. -/
theorem exists_perfect_of_hdvf (X₀ : HDVF K) :
    ∃ X' : HDVF K, X'.IsPerfect ∧
      (∀ q, X₀.primary q ⊆ X'.primary q) ∧ (∀ q, X₀.secondary q ⊆ X'.secondary q) :=
  exists_perfect_of_hdvf_aux _ X₀ le_rfl

/-- Given a subcomplex `L ≤ K` and an HDVF `X` on `L`, there exists a perfect HDVF `X'` on `K`
extending `X.primary` and `X.secondary` (`thm:dvf-completion`). -/
theorem exists_perfect_extension (L : K.CellularSubcomplex) (X : L.toCellularComplex.HDVF) :
    ∃ X' : HDVF K, X'.IsPerfect ∧
      (∀ (q : ℕ) (τ : L.toCellularComplex.Cell q), τ ∈ X.primary q → τ.1 ∈ X'.primary q) ∧
      (∀ (q : ℕ) (τ : L.toCellularComplex.Cell q), τ ∈ X.secondary q → τ.1 ∈ X'.secondary q) := by
  obtain ⟨X', hperf, hP, hS⟩ := (liftToSupercomplex L X).exists_perfect_of_hdvf
  exact ⟨X', hperf,
    fun q τ hτ ↦ hP q (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩),
    fun q τ hτ ↦ hS q (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)⟩

end Completion

end HDVF

/-- Every finite cellular chain complex `K` over a field `F` admits a perfect HDVF. -/
theorem exists_perfect (K : CellularComplex F) :
    ∃ X : HDVF K, X.IsPerfect := by
  let X0 : HDVF K :=
    { primary := fun _ ↦ ∅
      secondary := fun _ ↦ ∅
      critical := fun _ ↦ Finset.univ
      disjoint_ps := fun _ ↦ Finset.disjoint_empty_left _
      disjoint_pc := fun _ ↦ Finset.disjoint_empty_left _
      disjoint_sc := fun _ ↦ Finset.disjoint_empty_left _
      union_eq_univ := fun _ ↦ by simp
      secondary_zero := rfl
      bijective_blockBoundary := fun q ↦ by
        refine ⟨fun x₁ x₂ _ ↦ Subtype.ext (by
          have hx₁ : (x₁.1 : K.Chain (q + 1)) = 0 := Finsupp.support_eq_empty.mp
            (Finset.subset_empty.mp ((K.mem_spanCells_iff ∅ x₁.1).mp x₁.2))
          have hx₂ : (x₂.1 : K.Chain (q + 1)) = 0 := Finsupp.support_eq_empty.mp
            (Finset.subset_empty.mp ((K.mem_spanCells_iff ∅ x₂.1).mp x₂.2))
          exact hx₁.trans hx₂.symm),
          fun y ↦ ⟨0, Subtype.ext (by
            have hy : (y.1 : K.Chain q) = 0 := Finsupp.support_eq_empty.mp
              (Finset.subset_empty.mp ((K.mem_spanCells_iff ∅ y.1).mp y.2))
            rw [map_zero, Submodule.coe_zero, hy])⟩⟩ }
  obtain ⟨X', hperf, _⟩ := X0.exists_perfect_of_hdvf
  exact ⟨X', hperf⟩

end CellularComplex

end PaperLib.AlgebraicTopology
