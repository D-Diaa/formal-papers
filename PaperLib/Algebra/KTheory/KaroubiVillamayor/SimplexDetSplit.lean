/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup

/-!
# Polynomial Simplex Units, Stabilized Determinants, and Special Linear Simplicial Splitting

Following M. Karoubi and O. Villamayor (*Math. Z.* **121** (1971), 248–258) and H. Bass (*Algebraic
K-Theory*, Benjamin, 1968, Ch. XII), this module develops under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) polynomial-unit constancy, vertex
augmentation, and special-linear simplicial group reduction for `deltaGroup` and `AlgebraicK`:

1. **Polynomial Simplex Units and Vertex Augmentation over Integral Domains**:
   `vertexZeroHom`, `vertexZeroHom_comp_C`, `domain_poly_unit_eq_C`, `mvPoly_unit_eq_C`, and
   `units_map_baryHom_eq`.
2. **Stabilized Determinant Compatibility and Special Linear Simplicial Subgroup**:
   `det_stableMap`, `slStableSubgroup`, `slStableMap`, `slDeltaGroup`, and `slDeltaIncl`.
3. **Unconditional `SL_∞(Δ^•(R))` Isomorphism on Higher `AlgebraicK` (`2 ≤ m`)**:
   `det_eq_one_of_mem_mooreCycles`, `det_eq_one_of_mem_mooreHorns`, `slCyclesMulEquiv`,
   `slMooreHomotopyAddEquiv`, and `arithKEquivSLMoore`.
-/

public noncomputable section

open Matrix NumberField Polynomial TauCeti
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open scoped BigOperators NumberField

namespace PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplexDetSplit

universe u

/-! ### 1. Vertex Evaluation and Polynomial Unit Constancy over Integral Domains -/

/-- Origin vertex evaluation `X_b ↦ 0` from `MvPolynomial (Fin k) R` to `R`
(`\label{def:kv-sds-vertex}`). -/
@[expose] def vertexZeroHom (R : Type u) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin k) R →+* R :=
  MvPolynomial.eval 0

/-- `vertexZeroHom R k` is a left inverse to `MvPolynomial.C` (`\label{def:kv-sds-vertex}`). -/
@[simp]
theorem vertexZeroHom_comp_C (R : Type u) [CommRing R] (k : ℕ) :
    (vertexZeroHom R k).comp MvPolynomial.C = RingHom.id R := by
  ext r
  unfold vertexZeroHom
  exact MvPolynomial.eval_C r

/-- Pointwise evaluation `vertexZeroHom R k (MvPolynomial.C r) = r`
(`\label{def:kv-sds-vertex}`). -/
@[simp]
theorem vertexZeroHom_C (R : Type u) [CommRing R] (k : ℕ) (r : R) :
    vertexZeroHom R k (MvPolynomial.C r) = r :=
  MvPolynomial.eval_C r

/-- Univariate unit constancy over an integral domain: every `u : A[X]ˣ` lies in `Units.map C`
(`\label{thm:kv-sds-poly-units}`). -/
theorem domain_poly_unit_eq_C {A : Type u} [CommRing A] [IsDomain A]
    (u : (Polynomial A)ˣ) :
    ∃ v : Aˣ, Units.map Polynomial.C.toMonoidHom v = u := by
  have hu_ne : (u : Polynomial A) ≠ 0 := u.ne_zero
  have hi_ne : (↑u⁻¹ : Polynomial A) ≠ 0 := (u⁻¹).ne_zero
  have hdeg_mul : ((u : Polynomial A) * (↑u⁻¹ : Polynomial A)).natDegree =
      (u : Polynomial A).natDegree + (↑u⁻¹ : Polynomial A).natDegree :=
    Polynomial.natDegree_mul hu_ne hi_ne
  rw [Units.mul_inv, Polynomial.natDegree_one] at hdeg_mul
  have hdeg_u : (u : Polynomial A).natDegree = 0 := by omega
  have hdeg_i : (↑u⁻¹ : Polynomial A).natDegree = 0 := by omega
  have hu_eq : (u : Polynomial A) = Polynomial.C ((u : Polynomial A).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg_u
  have hi_eq : (↑u⁻¹ : Polynomial A) = Polynomial.C ((↑u⁻¹ : Polynomial A).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg_i
  have hmul1 : (u : Polynomial A).coeff 0 * (↑u⁻¹ : Polynomial A).coeff 0 = 1 := by
    have h := congrArg (fun p : Polynomial A ↦ p.coeff 0) (Units.mul_inv u)
    rw [hu_eq, hi_eq, ← Polynomial.C_mul, Polynomial.coeff_C_zero,
      ← map_one Polynomial.C, Polynomial.coeff_C_zero] at h
    exact h
  have hmul2 : (↑u⁻¹ : Polynomial A).coeff 0 * (u : Polynomial A).coeff 0 = 1 := by
    rw [mul_comm]
    exact hmul1
  refine ⟨⟨(u : Polynomial A).coeff 0, (↑u⁻¹ : Polynomial A).coeff 0, hmul1, hmul2⟩, ?_⟩
  exact Units.ext hu_eq.symm

/-- Multivariate unit constancy over an integral domain: every unit of `MvPolynomial (Fin k) R`
comes from a constant unit in `Rˣ` (`\label{thm:kv-sds-poly-units}`). -/
theorem mvPoly_unit_eq_C (R : Type u) [CommRing R] [IsDomain R] :
    ∀ (k : ℕ) (u : (MvPolynomial (Fin k) R)ˣ),
      ∃ v : Rˣ, Units.map MvPolynomial.C.toMonoidHom v = u
  | 0, u => by
      let e : MvPolynomial (Fin 0) R ≃+* R :=
        (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv
      let v : Rˣ := Units.map e.toRingHom.toMonoidHom u
      refine ⟨v, Units.ext ?_⟩
      change MvPolynomial.C (e (u : MvPolynomial (Fin 0) R)) = (u : MvPolynomial (Fin 0) R)
      have hsymm : ∀ r : R, e.symm r = MvPolynomial.C r := fun r ↦ rfl
      rw [← hsymm]
      exact e.symm_apply_apply (u : MvPolynomial (Fin 0) R)
  | k + 1, u => by
      let e : MvPolynomial (Fin (k + 1)) R ≃+* Polynomial (MvPolynomial (Fin k) R) :=
        (MvPolynomial.finSuccEquiv R k).toRingEquiv
      let uPoly : (Polynomial (MvPolynomial (Fin k) R))ˣ :=
        Units.map e.toRingHom.toMonoidHom u
      obtain ⟨uBase, huBase⟩ := domain_poly_unit_eq_C uPoly
      obtain ⟨v, hv⟩ := mvPoly_unit_eq_C R k uBase
      refine ⟨v, Units.ext ?_⟩
      apply e.injective
      have heC : e (MvPolynomial.C (v : R)) = Polynomial.C (MvPolynomial.C (v : R)) := by
        change MvPolynomial.finSuccEquiv R k (MvPolynomial.C (v : R)) = _
        rw [MvPolynomial.finSuccEquiv_apply]
        exact MvPolynomial.eval₂Hom_C _ _ (v : R)
      have hv_val : MvPolynomial.C (v : R) = (uBase : MvPolynomial (Fin k) R) :=
        congrArg Units.val hv
      have hu_val : Polynomial.C (uBase : MvPolynomial (Fin k) R) =
          e (u : MvPolynomial (Fin (k + 1)) R) :=
        congrArg Units.val huBase
      change e (MvPolynomial.C (v : R)) = e (u : MvPolynomial (Fin (k + 1)) R)
      rw [heC, hv_val, hu_val]

/-- Every `baryHom R θ` acts identically on units of `MvPolynomial (Fin q) R` via `vertexZeroHom`
whenever `R` is an integral domain (`\label{thm:kv-sds-poly-units}`). -/
theorem units_map_baryHom_eq (R : Type u) [CommRing R] [IsDomain R] {p q : ℕ}
    (θ : Fin (p + 1) →o Fin (q + 1)) (u : (MvPolynomial (Fin q) R)ˣ) :
    Units.map (baryHom R θ).toMonoidHom u =
      Units.map MvPolynomial.C.toMonoidHom
        (Units.map (vertexZeroHom R q).toMonoidHom u) := by
  obtain ⟨v, rfl⟩ := mvPoly_unit_eq_C R q u
  apply Units.ext
  change baryHom R θ (MvPolynomial.C (v : R)) =
    MvPolynomial.C (vertexZeroHom R q (MvPolynomial.C (v : R)))
  rw [baryHom_C, vertexZeroHom_C]

/-! ### 2. Stabilized Determinant Compatibility and the Special Linear Simplicial Subgroup -/

/-- Naturality of `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det` along `stableMap φ`
(`\label{prop:kv-sds-det-stable}`). -/
theorem det_stableMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : StableGeneralLinearGroup A) :
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det B (stableMap φ x) =
      Units.map φ.toMonoidHom
        (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det A x) := by
  obtain ⟨N, g, rfl⟩ := StableGeneralLinearGroup.exists_of x
  rw [stableMap_of, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of,
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det_of]
  exact Matrix.GeneralLinearGroup.map_det φ g

/-- Stabilized special linear subgroup `SL_∞(A) = ker(det : GL_∞(A) →* Aˣ)`
(`\label{def:kv-sds-sldelta}`). -/
@[expose] def slStableSubgroup (A : Type u) [CommRing A] :
    Subgroup (StableGeneralLinearGroup A) :=
  (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det A).ker

/-- Membership characterization for `slStableSubgroup A` (`\label{def:kv-sds-sldelta}`). -/
@[simp]
theorem mem_slStableSubgroup_iff {A : Type u} [CommRing A]
    {x : StableGeneralLinearGroup A} :
    x ∈ slStableSubgroup A ↔
      PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det A x = 1 :=
  Iff.rfl

/-- Functorial group homomorphism `slStableSubgroup A →* slStableSubgroup B` induced by
`φ : A →+* B` (`\label{def:kv-sds-sldelta}`). -/
@[expose] def slStableMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    slStableSubgroup A →* slStableSubgroup B where
  toFun x := ⟨stableMap φ x.1, by
    rw [mem_slStableSubgroup_iff, det_stableMap, x.2, map_one]⟩
  map_one' := Subtype.ext (map_one (stableMap φ))
  map_mul' x y := Subtype.ext (map_mul (stableMap φ) x.1 y.1)

/-- Underlying carrier evaluation of `slStableMap φ` (`\label{def:kv-sds-sldelta}`). -/
@[simp]
theorem coe_slStableMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : slStableSubgroup A) :
    (slStableMap φ x : StableGeneralLinearGroup B) = stableMap φ x.1 :=
  rfl

/-- Special linear simplicial group `k ↦ SL_∞(Δ^k(R))` inside `deltaGroup R`
(`\label{def:kv-sds-sldelta}`). -/
@[expose] def slDeltaGroup (R : Type u) [CommRing R] : SimplicialGroup.{u} where
  obj k := slStableSubgroup (MvPolynomial (Fin k) R)
  face k j := slStableMap (baryHom R (cofaceOrder k j))
  degen k j := slStableMap (baryHom R (codegenOrder k j))
  face_castSucc k j x := Subtype.ext ((deltaGroup R).face_castSucc k j x.1)
  face_succ k j x := Subtype.ext ((deltaGroup R).face_succ k j x.1)
  face_lt_degen k i j x hij := Subtype.ext ((deltaGroup R).face_lt_degen k i j x.1 hij)
  face_gt_degen k i j x hij := Subtype.ext ((deltaGroup R).face_gt_degen k i j x.1 hij)

/-- Canonical inclusion morphism `slDeltaGroup R → deltaGroup R` of simplicial groups
(`\label{def:kv-sds-sldelta}`). -/
@[expose] def slDeltaIncl (R : Type u) [CommRing R] :
    SimplicialGroupHom (slDeltaGroup R) (deltaGroup R) where
  app k := (slStableSubgroup (MvPolynomial (Fin k) R)).subtype
  comm_face _ _ _ := rfl

/-! ### 3. Unconditional `SL_∞(Δ^•(R))` Isomorphism on Higher `AlgebraicK` -/

/-- Over an integral domain `R`, vanishing of any single face `d_j(x) = 1` forces stabilized
determinant `1` (`\label{thm:kv-sds-sl-iso}`). -/
theorem det_eq_one_of_baryHom_face_eq_one {R : Type u} [CommRing R] [IsDomain R]
    {k : ℕ} (j : Fin (k + 2)) {x : StableGeneralLinearGroup (MvPolynomial (Fin (k + 1)) R)}
    (hx : (deltaGroup R).face k j x = 1) :
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det (MvPolynomial (Fin (k + 1)) R) x =
      1 := by
  obtain ⟨v, hv⟩ :=
    mvPoly_unit_eq_C R (k + 1)
      (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det (MvPolynomial (Fin (k + 1)) R) x)
  have hx' : stableMap (baryHom R (cofaceOrder k j)) x = 1 := hx
  have hdet_face : PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det (MvPolynomial (Fin k) R)
      (stableMap (baryHom R (cofaceOrder k j)) x) = 1 := by
    rw [hx', map_one]
  rw [det_stableMap, ← hv] at hdet_face
  have hC_map : Units.map (baryHom R (cofaceOrder k j)).toMonoidHom
      (Units.map MvPolynomial.C.toMonoidHom v) =
      Units.map MvPolynomial.C.toMonoidHom v :=
    Units.ext (baryHom_C R (cofaceOrder k j) (v : R))
  rw [hC_map] at hdet_face
  have hv1 : v = 1 := by
    have h0 := congrArg (Units.map (vertexZeroHom R k).toMonoidHom) hdet_face
    rw [map_one] at h0
    exact Units.ext (by
      have hval := congrArg Units.val h0
      simpa using hval)
  rw [← hv, hv1, map_one]

/-- Over an integral domain `R`, every Moore cycle `z ∈ mooreCycles (deltaGroup R) n` automatically
has stabilized determinant `1` (`\label{thm:kv-sds-sl-iso}`). -/
theorem det_eq_one_of_mem_mooreCycles (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
    {z : (deltaGroup R).obj (n + 1)} (hz : z ∈ mooreCycles (deltaGroup R) n) :
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det (MvPolynomial (Fin (n + 1)) R) z = 1 :=
  det_eq_one_of_baryHom_face_eq_one 0 ((mem_mooreCycles (deltaGroup R) n).mp hz 0)

/-- Over an integral domain `R`, every Moore horn `w ∈ mooreHorns (deltaGroup R) n` automatically
has stabilized determinant `1` (`\label{thm:kv-sds-sl-iso}`). -/
theorem det_eq_one_of_mem_mooreHorns (R : Type u) [CommRing R] [IsDomain R] (n : ℕ)
    {w : (deltaGroup R).obj (n + 2)} (hw : w ∈ mooreHorns (deltaGroup R) n) :
    PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det (MvPolynomial (Fin (n + 2)) R) w = 1 :=
  det_eq_one_of_baryHom_face_eq_one (0 : Fin (n + 2)).succ (hw.1 0)

/-- Multiplicative isomorphism `mooreCycles (slDeltaGroup R) n ≃* mooreCycles (deltaGroup R) n`
over any integral domain `R` (`\label{thm:kv-sds-sl-iso}`). -/
@[expose] def slCyclesMulEquiv (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    mooreCycles (slDeltaGroup R) n ≃* mooreCycles (deltaGroup R) n where
  toFun z := ⟨z.1.1,
    (mem_mooreCycles (deltaGroup R) n).mpr fun j ↦
      congrArg Subtype.val ((mem_mooreCycles (slDeltaGroup R) n).mp z.2 j)⟩
  invFun z := ⟨⟨z.1, det_eq_one_of_mem_mooreCycles R n z.2⟩,
    (mem_mooreCycles (slDeltaGroup R) n).mpr fun j ↦
      Subtype.ext ((mem_mooreCycles (deltaGroup R) n).mp z.2 j)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- `slCyclesMulEquiv R n` maps `mooreBdry (slDeltaGroup R) n` bijectively onto
`mooreBdry (deltaGroup R) n` (`\label{thm:kv-sds-sl-iso}`). -/
theorem map_slCyclesMulEquiv_mooreBdry (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    (mooreBdry (slDeltaGroup R) n).map (slCyclesMulEquiv R n).toMonoidHom =
      mooreBdry (deltaGroup R) n := by
  ext c
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨w, _, hw_eq⟩ := Subgroup.mem_map.mp hb
    have hb_val : b.1.1 = (deltaGroup R).face (n + 1) 0 w.1.1 :=
      congrArg (fun u : mooreCycles (slDeltaGroup R) n ↦ u.1.1) hw_eq.symm
    refine Subgroup.mem_map.mpr
      ⟨⟨w.1.1, fun j ↦ congrArg Subtype.val (w.2.1 j),
        (mem_mooreCycles (deltaGroup R) n).mpr fun j ↦
          congrArg Subtype.val ((mem_mooreCycles (slDeltaGroup R) n).mp w.2.2 j)⟩,
        Subgroup.mem_top _, Subtype.ext hb_val.symm⟩
  · intro hc
    obtain ⟨w, _, hw_eq⟩ := Subgroup.mem_map.mp hc
    have hc_val : c.1 = (deltaGroup R).face (n + 1) 0 w.1 :=
      congrArg Subtype.val hw_eq.symm
    let wSL : (slDeltaGroup R).obj (n + 2) := ⟨w.1, det_eq_one_of_mem_mooreHorns R n w.2⟩
    have hwSL : wSL ∈ mooreHorns (slDeltaGroup R) n :=
      ⟨fun j ↦ Subtype.ext (w.2.1 j),
        (mem_mooreCycles (slDeltaGroup R) n).mpr fun j ↦
          Subtype.ext ((mem_mooreCycles (deltaGroup R) n).mp w.2.2 j)⟩
    refine ⟨⟨(slDeltaGroup R).face (n + 1) 0 wSL, hwSL.2⟩,
      Subgroup.mem_map.mpr ⟨⟨wSL, hwSL⟩, Subgroup.mem_top _, rfl⟩,
      Subtype.ext hc_val.symm⟩

/-- `slCyclesMulEquiv R n` maps `mooreRels (slDeltaGroup R) n` onto `mooreRels (deltaGroup R) n`
(`\label{thm:kv-sds-sl-iso}`). -/
theorem map_slCyclesMulEquiv_mooreRels (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    (mooreRels (slDeltaGroup R) n).map (slCyclesMulEquiv R n).toMonoidHom =
      mooreRels (deltaGroup R) n := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.normalClosure_le_normal ?_
    rintro c (hc | ⟨x, y, rfl⟩)
    · change slCyclesMulEquiv R n c ∈ mooreRels (deltaGroup R) n
      refine Subgroup.subset_normalClosure (Or.inl ?_)
      rw [← map_slCyclesMulEquiv_mooreBdry R n]
      exact Subgroup.mem_map_of_mem _ hc
    · change slCyclesMulEquiv R n (x * y * x⁻¹ * y⁻¹) ∈ mooreRels (deltaGroup R) n
      refine Subgroup.subset_normalClosure
        (Or.inr ⟨slCyclesMulEquiv R n x, slCyclesMulEquiv R n y, ?_⟩)
      simp only [map_mul, map_inv]
  · intro c hc
    rw [Subgroup.mem_map]
    refine ⟨(slCyclesMulEquiv R n).symm c, ?_, (slCyclesMulEquiv R n).apply_symm_apply c⟩
    have hle : mooreRels (deltaGroup R) n ≤
        (mooreRels (slDeltaGroup R) n).comap (slCyclesMulEquiv R n).symm.toMonoidHom := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro d (hd | ⟨x, y, rfl⟩)
      · change (slCyclesMulEquiv R n).symm d ∈ mooreRels (slDeltaGroup R) n
        rw [← map_slCyclesMulEquiv_mooreBdry R n] at hd
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hd
        change (slCyclesMulEquiv R n).symm (slCyclesMulEquiv R n a) ∈ _
        rw [MulEquiv.symm_apply_apply]
        exact Subgroup.subset_normalClosure (Or.inl ha)
      · change (slCyclesMulEquiv R n).symm (x * y * x⁻¹ * y⁻¹) ∈
          mooreRels (slDeltaGroup R) n
        refine Subgroup.subset_normalClosure
          (Or.inr ⟨(slCyclesMulEquiv R n).symm x, (slCyclesMulEquiv R n).symm y, ?_⟩)
        simp only [map_mul, map_inv]
    exact hle hc

/-- Canonical additive isomorphism `mooreHomotopy (slDeltaGroup R) n ≃+ AlgebraicK R (n + 2)` over
any integral domain `R` (`\label{thm:kv-sds-sl-iso}`). -/
@[expose] def slMooreHomotopyAddEquiv (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    mooreHomotopy (slDeltaGroup R) n ≃+ AlgebraicK R (n + 2) := by
  let eMul : (mooreCycles (slDeltaGroup R) n ⧸ mooreRels (slDeltaGroup R) n) ≃*
      (mooreCycles (deltaGroup R) n ⧸ mooreRels (deltaGroup R) n) :=
    QuotientGroup.congr (mooreRels (slDeltaGroup R) n) (mooreRels (deltaGroup R) n)
      (slCyclesMulEquiv R n) (map_slCyclesMulEquiv_mooreRels R n)
  exact
    { toFun := fun a ↦ Additive.ofMul (eMul (Additive.toMul a))
      invFun := fun b ↦ Additive.ofMul (eMul.symm (Additive.toMul b))
      left_inv := fun a ↦ by
        change Additive.ofMul (eMul.symm (eMul (Additive.toMul a))) = a
        rw [eMul.symm_apply_apply]
        rfl
      right_inv := fun b ↦ by
        change Additive.ofMul (eMul (eMul.symm (Additive.toMul b))) = b
        rw [eMul.apply_symm_apply]
        rfl
      map_add' := fun a b ↦ by
        change Additive.ofMul (eMul (Additive.toMul a * Additive.toMul b)) = _
        rw [map_mul]
        rfl }

/-- Even-weight arithmetic K-group isomorphism
`AlgebraicK (𝓞 F₀) (2 * i - 2) ≃+ mooreHomotopy (slDeltaGroup (𝓞 F₀)) (2 * i - 4)` for `3 ≤ i`
(`\label{thm:kv-sds-sl-iso}`). -/
@[expose] def arithKEquivSLMoore (F₀ : Type) [Field F₀] {i : ℕ} (hi : 3 ≤ i) :
    AlgebraicK (𝓞 F₀) (2 * i - 2) ≃+ mooreHomotopy (slDeltaGroup (𝓞 F₀)) (2 * i - 4) := by
  have hdeg : 2 * i - 2 = (2 * i - 4) + 2 := by omega
  let eCast : AlgebraicK (𝓞 F₀) (2 * i - 2) ≃+ AlgebraicK (𝓞 F₀) ((2 * i - 4) + 2) :=
    hdeg ▸ AddEquiv.refl _
  exact eCast.trans (slMooreHomotopyAddEquiv (𝓞 F₀) (2 * i - 4)).symm

/-- Ground concrete producer exercising `vertexZeroHom`, `slDeltaGroup`, `slDeltaIncl`, and
`arithKEquivSLMoore` over `ℤ` and `ℚ` (`\label{prop:kv-sds-ground}`). -/
theorem ground_simplex_det_split :
    vertexZeroHom ℤ 2 (MvPolynomial.C 7) = 7 ∧
      (slDeltaIncl ℤ).app 1 1 = 1 ∧
      arithKEquivSLMoore ℚ (by norm_num : 3 ≤ 3) 0 = 0 :=
  ⟨vertexZeroHom_C ℤ 2 7, rfl, map_zero _⟩

end PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplexDetSplit
