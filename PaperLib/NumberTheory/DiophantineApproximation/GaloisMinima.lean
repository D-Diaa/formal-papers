module

public import PaperLib.NumberTheory.DiophantineApproximation.ExteriorLift
public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Galois Descent, Greedy Successive Minima, and Weighted Partial Pivoting

Provides:
1. Field-homomorphism and Galois invariance of `twistedHeight`, finite Galois composita in the
   same universe (`exists_compositum`, `exists_galoisClosure`), and RREF Galois descent for
   subspaces (`exists_liftSubmodule_of_galois_invariant`).
2. Greedy exact-infimum successive minima basis over a Galois closure
   (`exists_greedy_minima_basis`).
3. Weighted partial pivoting LU decomposition and row elimination at a single place
   (`exists_pivoted_lu_weighted`, `exists_pivoted_elim_weighted`).
-/

public noncomputable section

open Finset Function Module Polynomial Set Set.powersetCard Submodule TauCeti
  TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

universe u

/-! ### Section 3: Field-homomorphism invariance, finite composita, and Galois descent -/

section FieldHomAndGalois

/-- Tower invariance of `twistedHeight` for `K → E → F`. -/
theorem twistedHeight_lift_tower {K E F : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 0 < Q) (x : Fin n → E) :
    twistedHeight (liftForms K F L) (liftWeights K F c) Q (liftVec E F x) =
      twistedHeight (liftForms K E L) (liftWeights K E c) Q x := by
  rw [← liftForms_liftForms (K := K) (E := E) (F := F) L,
    ← liftWeights_liftWeights (K := K) (E := E) (F := F) c]
  exact twistedHeight_lift (S := liftPlaces K S)
    (liftForms_linearIndependent hL) (fun _ hv ↦ liftForms_out hLout hv)
    (fun _ hv ↦ liftWeights_out hcout hv) hQ x

/-- Invariance of `twistedHeight` under ANY `K`-algebra homomorphism `φ : E →ₐ[K] F`. -/
theorem twistedHeight_algHom {K E F : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra K F] (φ : E →ₐ[K] F)
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 0 < Q) (x : Fin n → E) :
    twistedHeight (liftForms K F L) (liftWeights K F c) Q (fun i ↦ φ (x i)) =
      twistedHeight (liftForms K E L) (liftWeights K E c) Q x := by
  let instAlg : Algebra E F := φ.toRingHom.toAlgebra
  have instTower : @IsScalarTower K E F _ _ _ :=
    @IsScalarTower.of_algebraMap_eq K E F _ _ _ _ instAlg _ fun k ↦ (φ.commutes k).symm
  exact @twistedHeight_lift_tower K E F _ _ _ _ _ _ _ _ instAlg instTower n S L c
    hL hLout hcout Q hQ x

/-- Galois invariance of `twistedHeight` under `σ : E ≃ₐ[K] E`. -/
theorem twistedHeight_galois {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (σ : E ≃ₐ[K] E)
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) {Q : ℝ} (hQ : 0 < Q) (x : Fin n → E) :
    twistedHeight (liftForms K E L) (liftWeights K E c) Q (fun i ↦ σ (x i)) =
      twistedHeight (liftForms K E L) (liftWeights K E c) Q x :=
  twistedHeight_algHom σ.toAlgHom hL hLout hcout hQ x

/-- Existence of a common finite Galois compositum in the same universe `Type u`. -/
theorem exists_compositum {K : Type u} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] (E : ι → Type u)
    [∀ h, Field (E h)] [∀ h, NumberField (E h)] [∀ h, Algebra K (E h)] :
    ∃ (G : Type u) (_ : Field G) (_ : NumberField G) (_ : Algebra K G) (_ : IsGalois K G),
      Nonempty (∀ h : ι, E h →ₐ[K] G) := by
  let ft : Fintype ι := Fintype.ofFinite ι
  have hpb (h : ι) : PowerBasis K (E h) :=
    Field.powerBasisOfFiniteOfSeparable K (E h)
  let P : ι → K[X] := fun h ↦ minpoly K (hpb h).gen
  let Q : K[X] := @Finset.prod ι K[X] _ (@Finset.univ ι ft) P
  let G : Type u := Q.SplittingField
  have hNF_G : NumberField G := numberField_splittingField Q
  have hNorm_G : Normal K G := inferInstance
  have hSep_G : Algebra.IsSeparable K G := inferInstance
  have hGal_G : IsGalois K G := IsGalois.mk
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral (hpb h).gen)
  have hQ_splits : (Q.map (algebraMap K G)).Splits :=
    Polynomial.SplittingField.splits Q
  have hφ (h : ι) : ∃ φ : E h →ₐ[K] G, True := by
    have hdvd : (P h).map (algebraMap K G) ∣ Q.map (algebraMap K G) :=
      Polynomial.map_dvd (algebraMap K G) (Finset.dvd_prod_of_mem P (@Finset.mem_univ ι ft h))
    have hQmap_ne : Q.map (algebraMap K G) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K G).injective).mpr hQ_ne
    have hPsplits : ((P h).map (algebraMap K G)).Splits := hQ_splits.of_dvd hQmap_ne hdvd
    have hPdeg : ((P h).map (algebraMap K G)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap K G).injective]
      have hpos : 0 < (P h).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (hpb h).gen)
      intro h0
      have hdeg0 : (P h).degree = ((0 : ℕ) : WithBot ℕ) := h0
      have hnat0 := Polynomial.natDegree_eq_of_degree_eq_some hdeg0
      omega
    obtain ⟨β, hβ⟩ := hPsplits.exists_eval_eq_zero hPdeg
    have hβ' : Polynomial.aeval β (minpoly K (hpb h).gen) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hβ
    exact ⟨(hpb h).lift β hβ', trivial⟩
  refine ⟨G, inferInstance, hNF_G, inferInstance, hGal_G, ⟨fun h ↦ (hφ h).choose⟩⟩

/-- Existence of a finite Galois closure of a single number field extension in `Type u`. -/
theorem exists_galoisClosure {K E : Type u} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] :
    ∃ (G : Type u) (_ : Field G) (_ : NumberField G) (_ : Algebra K G) (_ : IsGalois K G),
      Nonempty (E →ₐ[K] G) := by
  obtain ⟨G, _, hNF_G, _, hGal_G, ⟨φ⟩⟩ := exists_compositum (K := K) (ι := Unit) (fun _ ↦ E)
  exact ⟨G, inferInstance, hNF_G, inferInstance, hGal_G, ⟨φ ()⟩⟩

/-- Existence of a common finite Galois compositum of two number field extensions in `Type u`. -/
theorem exists_compositum₂ {K E₁ E₂ : Type u} [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Algebra K E₁]
    [Field E₂] [NumberField E₂] [Algebra K E₂] :
    ∃ (G : Type u) (_ : Field G) (_ : NumberField G) (_ : Algebra K G) (_ : IsGalois K G),
      Nonempty (E₁ →ₐ[K] G) ∧ Nonempty (E₂ →ₐ[K] G) := by
  let Es : Bool → Type u := fun b ↦ match b with | true => E₁ | false => E₂
  let instF : ∀ b : Bool, Field (Es b) := fun b ↦
    match b with | true => inferInstance | false => inferInstance
  let instNF : ∀ b : Bool, @NumberField (Es b) (instF b) := fun b ↦
    match b with | true => inferInstance | false => inferInstance
  let instA : ∀ b : Bool, @Algebra K (Es b) _ (instF b).toSemiring := fun b ↦
    match b with | true => inferInstance | false => inferInstance
  obtain ⟨G, _, hNF_G, _, hGal_G, ⟨φ⟩⟩ := @exists_compositum K _ _ Bool _ Es instF instNF instA
  exact ⟨G, inferInstance, hNF_G, inferInstance, hGal_G, ⟨φ true⟩, ⟨φ false⟩⟩

/-- **RREF Galois Descent for Subspaces**: any Galois-invariant `E`-subspace of `E^n`
(`IsGalois K E`, `[FiniteDimensional K E]`) descends to a `K`-subspace `W₀ ≤ K^n`. -/
theorem exists_liftSubmodule_of_galois_invariant {K E : Type*} [Field K] [Field E] [Algebra K E]
    [IsGalois K E] [FiniteDimensional K E] {n : ℕ} (W : Submodule E (Fin n → E))
    (hinv : ∀ (σ : E ≃ₐ[K] E) (x : Fin n → E), x ∈ W → (fun i ↦ σ (x i)) ∈ W) :
    ∃ W₀ : Submodule K (Fin n → K), liftSubmodule K E W₀ = W := by
  classical
  -- Find a pivot subset `P : Finset (Fin n)` such that restricting `W` to `P` is an isomorphism.
  let restr (P : Finset (Fin n)) : W →ₗ[E] (P → E) :=
    { toFun := fun w i ↦ w.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hex_P : ∃ P : Finset (Fin n), Function.Bijective (restr P) := by
    have hex_inj : ∃ P : Finset (Fin n), LinearMap.ker (restr P) = ⊥ :=
      ⟨Finset.univ, by
        rw [Submodule.eq_bot_iff]; intro w hw
        ext i; exact congrFun (LinearMap.mem_ker.mp hw) ⟨i, Finset.mem_univ i⟩⟩
    let S_inj : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun P ↦ LinearMap.ker (restr P) = ⊥
    have hSne : S_inj.Nonempty := by
      obtain ⟨P, hP⟩ := hex_inj
      exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩⟩
    obtain ⟨P, hPmem, hPmin⟩ := S_inj.exists_min_image Finset.card hSne
    have hPker : LinearMap.ker (restr P) = ⊥ := (Finset.mem_filter.mp hPmem).2
    have hPinj : Function.Injective (restr P) := LinearMap.ker_eq_bot.mp hPker
    refine ⟨P, hPinj, ?_⟩
    -- Surjectivity: if `restr P` were not surjective, some coordinate `i ∈ P` is redundant.
    rw [← LinearMap.range_eq_top]
    by_contra hntop
    have hlt : Module.finrank E (LinearMap.range (restr P)) < P.card := by
      have h1 := Submodule.finrank_lt hntop
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    have hle : Module.finrank E W < P.card := by
      rwa [LinearMap.finrank_range_of_inj hPinj] at hlt
    -- The `P.card` dual functionals `w ↦ w.1 i` (`i ∈ P`) are linearly dependent!
    have hnot_li : ¬ LinearIndependent E (fun i : P ↦ (LinearMap.proj i.1).comp W.subtype) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Subspace.dual_finrank_eq] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨g, hgsum, i₀, hi₀⟩ := hnot_li
    have hker_erase : LinearMap.ker (restr (P.erase i₀.1)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hzero_other : ∀ i : P, i ≠ i₀ → w.1 i.1 = 0 := fun i hi ↦
        congrFun (LinearMap.mem_ker.mp hw) ⟨i.1, Finset.mem_erase.mpr
          ⟨fun h ↦ hi (Subtype.ext h), i.2⟩⟩
      have hval := LinearMap.congr_fun hgsum w
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul, LinearMap.zero_apply] at hval
      rw [Finset.sum_eq_single i₀
        (fun i _ hi ↦ by rw [hzero_other i hi, mul_zero])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)] at hval
      have hi₀_zero : w.1 i₀.1 = 0 := (mul_eq_zero.mp hval).resolve_left hi₀
      refine hPinj ?_
      ext ⟨i, hi⟩
      by_cases h : (⟨i, hi⟩ : P) = i₀
      · rw [h]; exact hi₀_zero
      · exact hzero_other ⟨i, hi⟩ h
    have hcard_lt : (P.erase i₀.1).card < P.card := Finset.card_erase_lt_of_mem i₀.2
    have hmin_le := hPmin (P.erase i₀.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker_erase⟩)
    omega
  obtain ⟨P, hPbij⟩ := hex_P
  let eP : W ≃ₗ[E] (P → E) := LinearEquiv.ofBijective (restr P) hPbij
  -- Unique RREF basis vector `u p ∈ W` restricting to `Pi.single p 1` on `P`.
  let u : P → Fin n → E := fun p ↦ (eP.symm (Pi.single p (1 : E)) : Fin n → E)
  have hu_mem (p : P) : u p ∈ W := (eP.symm (Pi.single p (1 : E))).2
  have hu_restr (p q : P) : u p q.1 = if q = p then 1 else 0 := by
    have h1 : (eP (eP.symm (Pi.single p (1 : E)))) q = (Pi.single p (1 : E) : P → E) q :=
      congrFun (eP.apply_symm_apply (Pi.single p (1 : E))) q
    rw [Pi.single_apply] at h1
    exact h1
  -- Every `u p` is fixed by `Gal(E/K)`, hence has coordinates in `K`.
  have hu_fixed (p : P) (σ : E ≃ₐ[K] E) : (fun i ↦ σ (u p i)) = u p := by
    have hmem : (fun i ↦ σ (u p i)) ∈ W := hinv σ (u p) (hu_mem p)
    have hrestr_eq : eP ⟨fun i ↦ σ (u p i), hmem⟩ = eP (eP.symm (Pi.single p (1 : E))) := by
      ext q
      rw [eP.apply_symm_apply]
      change σ (u p q.1) = (Pi.single p (1 : E) : P → E) q
      rw [hu_restr p q, Pi.single_apply]
      split_ifs <;> simp
    exact congrArg Subtype.val (eP.injective hrestr_eq)
  have hu_in_K (p : P) (i : Fin n) : ∃ c : K, algebraMap K E c = u p i := by
    have hbot : u p i ∈ (⊥ : IntermediateField K E) :=
      (IsGalois.mem_bot_iff_fixed (u p i)).mpr fun σ ↦ congrFun (hu_fixed p σ) i
    exact IntermediateField.mem_bot.mp hbot
  let uK : P → Fin n → K := fun p i ↦ Classical.choose (hu_in_K p i)
  have huK_lift (p : P) : liftVec K E (uK p) = u p := by
    ext i; exact Classical.choose_spec (hu_in_K p i)
  refine ⟨Submodule.span K (Set.range uK), ?_⟩
  refine le_antisymm ?_ ?_
  · have hW₀_le : ∀ z ∈ Submodule.span K (Set.range uK), liftVec K E z ∈ W := by
      intro z hz
      refine Submodule.span_induction (p := fun y _ ↦ liftVec K E y ∈ W) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨p, rfl⟩; rw [huK_lift p]; exact hu_mem p
      · have h0 : liftVec K E (0 : Fin n → K) = 0 := (liftVec_eq_zero_iff 0).mpr rfl
        rw [h0]; exact W.zero_mem
      · intro x y _ _ hx hy
        have hadd : liftVec K E (x + y) = liftVec K E x + liftVec K E y := by
          ext i; simp [liftVec_apply]
        rw [hadd]; exact W.add_mem hx hy
      · intro a x _ hx
        have hsmul : liftVec K E (a • x) = (algebraMap K E a) • liftVec K E x := by
          ext i; simp [liftVec_apply]
        rw [hsmul]; exact W.smul_mem _ hx
    -- Show `liftSubmodule K E W₀ ≤ W` using a basis of `W₀` (avoids unfolding `liftSubmodule`).
    let W₀ := Submodule.span K (Set.range uK)
    let b₀ := Module.finBasis K W₀
    let bE := liftBasis (K := K) (E := E) b₀
    intro y hy
    have hsum := congrArg (fun v : liftSubmodule K E W₀ ↦ (v : Fin n → E))
      (bE.sum_repr ⟨y, hy⟩).symm
    rw [Submodule.coe_sum] at hsum; dsimp only at hsum; rw [hsum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, liftBasis_coe]
    exact W.smul_mem _ (hW₀_le _ (b₀ k).2)
  · intro y hy
    have hy_eq : y = ∑ p : P, y p.1 • u p := by
      have h1 : eP ⟨y, hy⟩ = eP ⟨∑ p : P, y p.1 • u p,
          Submodule.sum_mem _ fun p _ ↦ W.smul_mem _ (hu_mem p)⟩ := by
        ext q
        change y q.1 = (∑ p : P, y p.1 • u p) q.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu_restr]
        rw [Finset.sum_eq_single q (fun p _ hp ↦ by simp [hp.symm])
          (fun h ↦ (h (Finset.mem_univ q)).elim)]
        simp
      exact congrArg Subtype.val (eP.injective h1)
    rw [hy_eq]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    rw [← huK_lift p]
    exact mem_liftSubmodule_of_mem (Submodule.subset_span ⟨p, rfl⟩)

end FieldHomAndGalois

/-! ### Section 4: Greedy exact-infimum successive minima basis -/

section GreedyMinima

/-- Pushing forward a linearly independent family of vectors along a ring homomorphism preserves
linear independence. -/
theorem linearIndependent_map_ringHom {E F : Type*} [Field E] [Field F]
    (φ : E →+* F) {k n : ℕ} {v : Fin k → Fin n → E} (hv : LinearIndependent E v) :
    LinearIndependent F (fun i l ↦ φ (v i l)) := by
  have hpl : extPlucker (q := k) v ≠ 0 := (extPlucker_ne_zero_iff v).mpr hv
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hpl
  refine (extPlucker_ne_zero_iff (fun i l ↦ φ (v i l))).mp fun h0 ↦ ha (φ.injective ?_)
  have h1 := congrFun h0 a
  rw [extPlucker_map φ v a, Pi.zero_apply] at h1
  rw [Pi.zero_apply, map_zero]
  exact h1

/-- Inductive step for building the first `k ≤ n` greedy exact-infimum successive minima vectors. -/
private theorem exists_greedy_minima_step {K : Type u} [Field K] [NumberField K]
    {n : ℕ} {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {cmin : ℝ} (hcmin_pos : 0 < cmin)
    (hcmin_le : ∀ (F : Type u) [Field F] [NumberField F] [Algebra K F] (y : Fin n → F),
      y ≠ 0 → cmin ≤ twistedHeight (liftForms K F L) (liftWeights K F c) Q y) :
    ∀ k : ℕ, k ≤ n →
      ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
        (v : Fin k → Fin n → E) (μ : Fin k → ℝ),
        LinearIndependent E v ∧
        (∀ j, cmin ≤ μ j) ∧
        Monotone μ ∧
        (∀ j, μ j ≤ twistedHeight (liftForms K E L) (liftWeights K E c) Q (v j)) ∧
        (∀ j, twistedHeight (liftForms K E L) (liftWeights K E c) Q (v j) ≤ (3 / 2 : ℝ) * μ j) ∧
        (∀ (j : Fin k) (F : Type u) [Field F] [NumberField F] [Algebra K F]
          (ψ : E →ₐ[K] F) (y : Fin n → F),
          y ∉ Submodule.span F (Set.range fun i : Fin j.1 ↦ fun l ↦ ψ (v ⟨i.1, by omega⟩ l)) →
          μ j ≤ twistedHeight (liftForms K F L) (liftWeights K F c) Q y) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨K, inferInstance, inferInstance, inferInstance, Fin.elim0, Fin.elim0,
      linearIndependent_empty_type, fun j ↦ j.elim0, fun i _ _ ↦ i.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    intro hkn
    obtain ⟨E, _, hNF_E, _, v, μ, hv_li, hμ_cmin, hμ_mono, hμ_lo, hμ_hi, hμ_inf⟩ :=
      ih (Nat.le_of_succ_le hkn)
    let A : Set ℝ := {t | ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
      (ψ : E →ₐ[K] F) (y : Fin n → F),
      y ∉ Submodule.span F (Set.range fun i : Fin k ↦ fun l ↦ ψ (v i l)) ∧
      t = twistedHeight (liftForms K F L) (liftWeights K F c) Q y}
    have hA_ne : A.Nonempty := by
      have hlt : Module.finrank E (Submodule.span E (Set.range v)) <
          Module.finrank E (Fin n → E) := by
        rw [finrank_span_eq_card hv_li, Fintype.card_fin, Module.finrank_fin_fun]
        omega
      have hntop : Submodule.span E (Set.range v) ≠ ⊤ := by
        intro htop; rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin n → E, y₀ ∉ Submodule.span E (Set.range v) := by
        by_contra hall; push Not at hall
        exact hntop (Submodule.eq_top_iff'.mpr hall)
      refine ⟨twistedHeight (liftForms K E L) (liftWeights K E c) Q y₀,
        E, inferInstance, hNF_E, inferInstance, AlgHom.id K E, y₀, ?_, rfl⟩
      simpa using hy₀
    have hA_lb : ∀ t ∈ A, cmin ≤ t := by
      rintro _ ⟨F, _, _, _, ψ, y, hy, rfl⟩
      exact hcmin_le F y (fun h0 ↦ hy (h0 ▸ Submodule.zero_mem _))
    have hA_bdd : BddBelow A := ⟨cmin, hA_lb⟩
    set μk : ℝ := sInf A
    have hμk_cmin : cmin ≤ μk := le_csInf hA_ne hA_lb
    have hμk_pos : 0 < μk := hcmin_pos.trans_le hμk_cmin
    have hlt_32 : μk < (3 / 2 : ℝ) * μk := by linarith
    obtain ⟨t, htA, ht_lt⟩ := exists_lt_of_csInf_lt hA_ne hlt_32
    obtain ⟨E', _, hNF_E', _, ψ₀, yk, hyk_nmem, rfl⟩ := htA
    let v' : Fin (k + 1) → Fin n → E' := Fin.snoc (fun i l ↦ ψ₀ (v i l)) yk
    let μ' : Fin (k + 1) → ℝ := Fin.snoc μ μk
    have hv_map_li : LinearIndependent E' (fun i : Fin k ↦ fun l ↦ ψ₀ (v i l)) :=
      linearIndependent_map_ringHom ψ₀.toRingHom hv_li
    have hv'_li : LinearIndependent E' v' := by
      refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
      rw [Fin.sum_univ_castSucc] at hg
      have hgk : g (Fin.last k) = 0 := by
        by_contra hne
        apply hyk_nmem
        have h1 : g (Fin.last k) • yk =
            -(∑ i : Fin k, g i.castSucc • (fun l ↦ ψ₀ (v i l))) := by
          have := eq_neg_of_add_eq_zero_right hg
          simpa [v'] using this
        have hyk_eq : yk = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) •
            (fun l ↦ ψ₀ (v i l)) := by
          calc yk = (g (Fin.last k))⁻¹ • (g (Fin.last k) • yk) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (g (Fin.last k))⁻¹ • -(∑ i : Fin k, g i.castSucc • (fun l ↦ ψ₀ (v i l))) := by
                rw [h1]
            _ = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • (fun l ↦ ψ₀ (v i l)) := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← neg_smul, smul_smul, neg_mul]
        rw [hyk_eq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      intro j
      refine Fin.lastCases hgk (fun i ↦ ?_) j
      rw [hgk, zero_smul, add_zero] at hg
      exact Fintype.linearIndependent_iff.mp hv_map_li (fun i ↦ g i.castSucc)
        (by simpa [v'] using hg) i
    have hμ'_cmin : ∀ j, cmin ≤ μ' j := fun j ↦
      Fin.lastCases (by simpa [μ'] using hμk_cmin) (fun i ↦ by simpa [μ'] using hμ_cmin i) j
    have hμ'_le_k : ∀ i : Fin k, μ i ≤ μk := fun i ↦ by
      refine le_csInf hA_ne ?_
      rintro _ ⟨F, _, _, _, ψ, y, hy, rfl⟩
      have hy_small : y ∉ Submodule.span F
          (Set.range fun r : Fin i.1 ↦ fun l ↦ ψ (v ⟨r.1, by omega⟩ l)) := by
        intro hmem
        apply hy
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨r, rfl⟩
        exact ⟨⟨r.1, by omega⟩, rfl⟩
      exact hμ_inf i F ψ y hy_small
    have hμ'_mono : Monotone μ' := by
      intro a b hab
      refine Fin.lastCases (fun _ ↦ ?_) (fun i hab' ↦ ?_) b hab
      · refine Fin.lastCases le_rfl (fun r ↦ ?_) a
        simpa [μ'] using hμ'_le_k r
      · refine Fin.lastCases (fun h ↦ ?_) (fun r h ↦ ?_) a hab'
        · have hle : k ≤ i.1 := Fin.le_iff_val_le_val.mp h
          exact (not_le_of_gt i.isLt hle).elim
        · simpa [μ'] using hμ_mono (Fin.castSucc_le_castSucc_iff.mp h)
    have hμ'_lo : ∀ j, μ' j ≤ twistedHeight (liftForms K E' L) (liftWeights K E' c) Q (v' j) :=
      fun j ↦ Fin.lastCases (by
          simpa [μ', v'] using csInf_le hA_bdd ⟨E', inferInstance, hNF_E', inferInstance, ψ₀, yk,
            hyk_nmem, rfl⟩)
        (fun i ↦ by
          simp only [μ', v', Fin.snoc_castSucc]
          rw [twistedHeight_algHom ψ₀ hL hLout hcout hQ (v i)]
          exact hμ_lo i) j
    have hμ'_hi : ∀ j, twistedHeight (liftForms K E' L) (liftWeights K E' c) Q (v' j) ≤
        (3 / 2 : ℝ) * μ' j :=
      fun j ↦ Fin.lastCases (by simpa [μ', v'] using ht_lt.le)
        (fun i ↦ by
          simp only [μ', v', Fin.snoc_castSucc]
          rw [twistedHeight_algHom ψ₀ hL hLout hcout hQ (v i)]
          exact hμ_hi i) j
    have hμ'_inf : ∀ (j : Fin (k + 1)) (F : Type u) [Field F] [NumberField F] [Algebra K F]
        (ψ : E' →ₐ[K] F) (y : Fin n → F),
        y ∉ Submodule.span F (Set.range fun i : Fin j.1 ↦ fun l ↦ ψ (v' ⟨i.1, by omega⟩ l)) →
        μ' j ≤ twistedHeight (liftForms K F L) (liftWeights K F c) Q y := by
      intro j F _ _ _ ψ y hy
      refine Fin.lastCases (fun hy' ↦ ?_) (fun i hy' ↦ ?_) j hy
      · simp only [μ', Fin.snoc_last]
        refine csInf_le hA_bdd ⟨F, inferInstance, inferInstance, inferInstance,
          ψ.comp ψ₀, y, ?_, rfl⟩
        have hrange : (Set.range fun r : Fin k ↦ fun l ↦ (ψ.comp ψ₀) (v r l)) =
            Set.range fun r : Fin (Fin.last k).1 ↦ fun l ↦ ψ (v' ⟨r.1, by omega⟩ l) := by
          congr 1; funext r l
          have hv_eq : v' ⟨r.1, by omega⟩ = fun l ↦ ψ₀ (v r l) := by
            simp [v', Fin.snoc]
          simp [hv_eq]
        rwa [hrange]
      · simp only [μ', Fin.snoc_castSucc]
        refine hμ_inf i F (ψ.comp ψ₀) y ?_
        have hrange : (Set.range fun r : Fin i.1 ↦ fun l ↦ (ψ.comp ψ₀) (v ⟨r.1, by omega⟩ l)) =
            Set.range fun r : Fin i.castSucc.1 ↦ fun l ↦ ψ (v' ⟨r.1, by omega⟩ l) := by
          congr 1; funext r l
          have hrk : r.1 < k := lt_trans r.isLt i.isLt
          have hv_eq : v' ⟨r.1, by omega⟩ = fun l ↦ ψ₀ (v ⟨r.1, hrk⟩ l) := by
            simp [v', Fin.snoc, hrk]
          simp [hv_eq]
        rwa [hrange]
    exact ⟨E', inferInstance, hNF_E', inferInstance, v', μ', hv'_li, hμ'_cmin, hμ'_mono,
      hμ'_lo, hμ'_hi, hμ'_inf⟩

/-- **Greedy Exact-Infimum Successive Minima Basis**: for any admissible twisted system `(L, c, Q)`
over `K : Type u`, there exist a finite Galois extension `G / K` in `Type u`, a `G`-basis
`v : Fin n → Fin n → G`, and monotone positive numbers `μ : Fin n → ℝ` such that:
1. `μ j ≤ H_G(v j) ≤ (3 / 2) * μ j`,
2. `μ j ≤ H_F(y)` for EVERY finite extension `F / K`, `ψ : G →ₐ[K] F`, and
   `y ∉ span_F(ψ v_0, ..., ψ v_{j-1})`,
3. `∏ j, μ j ≤ absMinkowskiConst n * twistedSubspaceDet L c Q ⊤` (when `1 ≤ n`). -/
theorem exists_greedy_minima_basis {K : Type u} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) :
    ∃ (G : Type u) (_ : Field G) (_ : NumberField G) (_ : Algebra K G) (_ : IsGalois K G)
      (v : Fin n → Fin n → G) (μ : Fin n → ℝ),
      LinearIndependent G v ∧
      (∀ j, 0 < μ j) ∧
      Monotone μ ∧
      (∀ j, μ j ≤ twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j)) ∧
      (∀ j, twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j) ≤ (3 / 2 : ℝ) * μ j) ∧
      (∀ (j : Fin n) (F : Type u) [Field F] [NumberField F] [Algebra K F]
        (ψ : G →ₐ[K] F) (y : Fin n → F),
        y ∉ Submodule.span F (Set.range fun i : Fin j.1 ↦ fun l ↦ ψ (v ⟨i.1, by omega⟩ l)) →
        μ j ≤ twistedHeight (liftForms K F L) (liftWeights K F c) Q y) ∧
      ∏ j : Fin n, μ j ≤ absMinkowskiConst n * twistedSubspaceDet L c Q ⊤ := by
  classical
  obtain ⟨cmin, hcmin_pos, hcmin_le⟩ := exists_twistedHeight_ge_uniform hL hLout hcout hQ
  obtain ⟨E, _, hNF_E, _, vE, μ, hvE_li, hμ_cmin, hμ_mono, hμ_lo, hμ_hi, hμ_inf⟩ :=
    exists_greedy_minima_step hL hLout hcout hQ hcmin_pos hcmin_le n le_rfl
  obtain ⟨G, _, hNF_G, _, hGal_G, ⟨φ⟩⟩ := exists_galoisClosure (K := K) (E := E)
  let v : Fin n → Fin n → G := fun j l ↦ φ (vE j l)
  have hv_li : LinearIndependent G v := linearIndependent_map_ringHom φ.toRingHom hvE_li
  have hμ_pos (j : Fin n) : 0 < μ j := hcmin_pos.trans_le (hμ_cmin j)
  have hμ_lo_G (j : Fin n) : μ j ≤ twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j) := by
    rw [twistedHeight_algHom φ hL hLout hcout hQ (vE j)]; exact hμ_lo j
  have hμ_hi_G (j : Fin n) :
      twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j) ≤ (3 / 2 : ℝ) * μ j := by
    rw [twistedHeight_algHom φ hL hLout hcout hQ (vE j)]; exact hμ_hi j
  have hμ_inf_G : ∀ (j : Fin n) (F : Type u) [Field F] [NumberField F] [Algebra K F]
      (ψ : G →ₐ[K] F) (y : Fin n → F),
      y ∉ Submodule.span F (Set.range fun i : Fin j.1 ↦ fun l ↦ ψ (v ⟨i.1, by omega⟩ l)) →
      μ j ≤ twistedHeight (liftForms K F L) (liftWeights K F c) Q y := fun j F _ _ _ ψ y hy ↦
    hμ_inf j F (ψ.comp φ) y (by simpa [v] using hy)
  -- Compare `∏ μ j` with Minkowski's basis via a common compositum `F`.
  have hprod_le : ∏ j : Fin n, μ j ≤ absMinkowskiConst n * twistedSubspaceDet L c Q ⊤ := by
    have htop_rank : Module.finrank K (⊤ : Submodule K (Fin n → K)) = n := by
      rw [finrank_top, Module.finrank_fin_fun]
    obtain ⟨EM, _, hNF_EM, _, u, _, hu_li, hu_prod⟩ :=
      exists_basis_twistedHeight_prod_le hn hL hLout hcout hQ htop_rank
    obtain ⟨F, _, hNF_F, _, _, ⟨ψG⟩, ⟨ψM⟩⟩ :=
      exists_compositum₂ (K := K) (E₁ := G) (E₂ := EM)
    let hu_ht : Fin n → ℝ :=
      fun i ↦ twistedHeight (liftForms K EM L) (liftWeights K EM c) Q (u i)
    let σ : Equiv.Perm (Fin n) := Tuple.sort hu_ht
    have hsort_mono : Monotone (hu_ht ∘ σ) := Tuple.monotone_sort hu_ht
    have huF_li : LinearIndependent F (fun j : Fin n ↦ fun l ↦ ψM (u (σ j) l)) :=
      linearIndependent_map_ringHom ψM.toRingHom (hu_li.comp σ σ.injective)
    have hμ_le_u (j : Fin n) :
        μ j ≤ twistedHeight (liftForms K EM L) (liftWeights K EM c) Q (u (σ j)) := by
      let f_v : Fin j.1 → Fin n → F := fun i l ↦ ψG (v ⟨i.1, by omega⟩ l)
      let Wj := Submodule.span F (Set.range f_v)
      have hWj_rank : Module.finrank F Wj ≤ j.1 := by
        calc Module.finrank F Wj
            ≤ (Set.range f_v).toFinset.card := finrank_span_le_card _
          _ = (Finset.univ.image f_v).card := by rw [Set.toFinset_range]
          _ ≤ (Finset.univ : Finset (Fin j.1)).card := Finset.card_image_le
          _ = j.1 := Finset.card_fin j.1
      have hex_out : ∃ i : Fin n, i ≤ j ∧ (fun l ↦ ψM (u (σ i) l)) ∉ Wj := by
        by_contra hall; push Not at hall
        let sub_u : Fin (j.1 + 1) → Fin n → F :=
          fun r l ↦ ψM (u (σ ⟨r.1, by omega⟩) l)
        have hsub_li : LinearIndependent F sub_u :=
          huF_li.comp (fun r : Fin (j.1 + 1) ↦ (⟨r.1, by omega⟩ : Fin n))
            (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        have hsub_le : Submodule.span F (Set.range sub_u) ≤ Wj := by
          rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          exact hall ⟨r.1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
        have hrank_le := Submodule.finrank_mono hsub_le
        rw [finrank_span_eq_card hsub_li, Fintype.card_fin] at hrank_le
        omega
      obtain ⟨i, hij, hi_out⟩ := hex_out
      calc μ j ≤ twistedHeight (liftForms K F L) (liftWeights K F c) Q
            (fun l ↦ ψM (u (σ i) l)) :=
            hμ_inf_G j F ψG _ hi_out
        _ = twistedHeight (liftForms K EM L) (liftWeights K EM c) Q (u (σ i)) :=
            twistedHeight_algHom ψM hL hLout hcout hQ (u (σ i))
        _ ≤ twistedHeight (liftForms K EM L) (liftWeights K EM c) Q (u (σ j)) :=
            hsort_mono hij
    calc ∏ j : Fin n, μ j
        ≤ ∏ j : Fin n, twistedHeight (liftForms K EM L) (liftWeights K EM c) Q (u (σ j)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (hμ_pos j).le) fun j _ ↦ hμ_le_u j
      _ = ∏ j : Fin n, twistedHeight (liftForms K EM L) (liftWeights K EM c) Q (u j) :=
          Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
      _ ≤ absMinkowskiConst n * twistedSubspaceDet L c Q ⊤ := hu_prod
  exact ⟨G, inferInstance, hNF_G, inferInstance, hGal_G, v, μ, hv_li, hμ_pos, hμ_mono,
    hμ_lo_G, hμ_hi_G, hμ_inf_G, hprod_le⟩

end GreedyMinima

/-! ### Section 5: Weighted partial pivoting LU decomposition at a single place -/

section WeightedPartialPivoting

/-- **Weighted Partial Pivoting LU Decomposition**: given an invertible `N × N` matrix `M` over `K`,
a place `v₀ : Place K`, and positive row weights `W : Fin N → ℝ`, there exist a row permutation `π`,
a unit lower-triangular matrix `L`, and an upper-triangular matrix `U` such that
`M.submatrix π id = L * U` and `W (π a) * normAbs v₀ (L a j) ≤ W (π j)` for all `j ≤ a`. -/
theorem exists_pivoted_lu_weighted {K : Type*} [Field K] [NumberField K]
    (v₀ : Place K) : ∀ (N : ℕ) (M : Matrix (Fin N) (Fin N) K) (W : Fin N → ℝ),
    M.det ≠ 0 → (∀ a, 0 < W a) →
    ∃ (π : Equiv.Perm (Fin N)) (L U : Matrix (Fin N) (Fin N) K),
      M.submatrix π id = L * U ∧
      (∀ a, L a a = 1) ∧
      (∀ a b, a < b → L a b = 0) ∧
      (∀ a b, b < a → U a b = 0) ∧
      (∀ a, U a a ≠ 0) ∧
      (∀ a j, j ≤ a → W (π a) * normAbs v₀ (L a j) ≤ W (π j)) := by
  classical
  intro N
  induction N with
  | zero =>
    intro M W _ _
    refine ⟨Equiv.refl _, 1, 1, ?_, fun a ↦ a.elim0, fun a ↦ a.elim0,
      fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
    ext a; exact a.elim0
  | succ N ih =>
    intro M W hMdet hWpos
    -- Step 1: pick row `a₀` maximizing `W a * normAbs v₀ (M a 0)`.
    obtain ⟨a₀, _, ha₀_max⟩ := (Finset.univ : Finset (Fin (N + 1))).exists_max_image
      (fun a ↦ W a * normAbs v₀ (M a 0)) ⟨0, Finset.mem_univ 0⟩
    have ha₀_ne : M a₀ 0 ≠ 0 := by
      intro h0
      apply hMdet
      refine Matrix.det_eq_zero_of_column_eq_zero 0 fun a ↦ ?_
      have hle : W a * normAbs v₀ (M a 0) ≤ 0 := by
        simpa [h0] using ha₀_max a (Finset.mem_univ a)
      have hna0 : normAbs v₀ (M a 0) ≤ 0 := nonpos_of_mul_nonpos_right hle (hWpos a)
      by_contra hne
      exact not_lt.mpr hna0 (normAbs_pos v₀ hne)
    let τ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 a₀
    let M' : Matrix (Fin (N + 1)) (Fin (N + 1)) K := M.submatrix τ id
    let W' : Fin (N + 1) → ℝ := W ∘ τ
    have hM'00 : M' 0 0 ≠ 0 := by simpa [M', τ] using ha₀_ne
    have hW'pos (a : Fin (N + 1)) : 0 < W' a := hWpos (τ a)
    have hM'max (a : Fin (N + 1)) : W' a * normAbs v₀ (M' a 0) ≤ W' 0 * normAbs v₀ (M' 0 0) := by
      simpa [M', W', τ] using ha₀_max (τ a) (Finset.mem_univ _)
    -- Step 2: form elimination multipliers `ℓ` and Schur complement `S : Matrix (Fin N) (Fin N) K`.
    let ℓ : Fin N → K := fun i ↦ M' i.succ 0 / M' 0 0
    let S : Matrix (Fin N) (Fin N) K := fun i j ↦ M' i.succ j.succ - ℓ i * M' 0 j.succ
    have hℓ_bound (i : Fin N) : W' i.succ * normAbs v₀ (ℓ i) ≤ W' 0 := by
      have hpos : 0 < normAbs v₀ (M' 0 0) := normAbs_pos v₀ hM'00
      rw [show ℓ i = M' i.succ 0 / M' 0 0 from rfl, map_div₀, ← mul_div_assoc,
        div_le_iff₀ hpos]
      exact hM'max i.succ
    -- Step 3: `S.det ≠ 0` via block-elimination factorization of `M'`.
    have hSdet : S.det ≠ 0 := by
      let E_elim : Matrix (Fin (N + 1)) (Fin (N + 1)) K := fun a b ↦
        if a = b then 1 else if b = 0 then -(M' a 0 / M' 0 0) else 0
      have hE_tri : E_elim.IsLowerTriangular := by
        intro a b hab
        have hne : a ≠ b := ne_of_lt hab
        have hb0 : b ≠ 0 := fun h ↦ by subst h; exact Nat.not_lt_zero a.1 hab
        simp [E_elim, hne, hb0]
      have hEdet : E_elim.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular E_elim hE_tri]
        exact Finset.prod_eq_one fun a _ ↦ by simp [E_elim]
      let EM := E_elim * M'
      have hEM00 : EM 0 0 = M' 0 0 := by
        dsimp only [EM]
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · simp [E_elim]
        · intro k _ hk; simp [E_elim, hk, hk.symm]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      have hEM_col0 (i : Fin N) : EM i.succ 0 = 0 := by
        dsimp only [EM]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have htail : ∑ k : Fin N, E_elim i.succ k.succ * M' k.succ 0 = M' i.succ 0 := by
          rw [Finset.sum_eq_single i]
          · simp [E_elim]
          · intro k _ hki
            simp [E_elim, Fin.succ_injective _ |>.ne hki.symm]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [htail]
        simp only [E_elim, Fin.succ_ne_zero, ↓reduceIte, neg_mul]
        rw [div_mul_cancel₀ _ hM'00, neg_add_cancel]
      have hEM_sub (i j : Fin N) : EM i.succ j.succ = S i j := by
        dsimp only [EM]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have htail : ∑ k : Fin N, E_elim i.succ k.succ * M' k.succ j.succ = M' i.succ j.succ := by
          rw [Finset.sum_eq_single i]
          · simp [E_elim]
          · intro k _ hki
            simp [E_elim, Fin.succ_injective _ |>.ne hki.symm]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [htail]
        simp only [E_elim, Fin.succ_ne_zero, ↓reduceIte, neg_mul, S, ℓ]
        ring
      have hEMdet : EM.det = M' 0 0 * S.det := by
        rw [Matrix.det_succ_column_zero]
        rw [Finset.sum_eq_single 0]
        · simp only [Fin.val_zero, pow_zero, one_mul, hEM00]
          congr 1
          exact congrArg Matrix.det (by ext i j; simp [Matrix.submatrix_apply, hEM_sub])
        · intro a _ ha
          obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero ha
          simp [hEM_col0 i]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      have hM'det : M'.det ≠ 0 := by
        rw [show M' = M.submatrix τ id from rfl, Matrix.det_permute]
        exact mul_ne_zero
          (by rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]) hMdet
      intro hS0
      have h1 : EM.det = 0 := by rw [hEMdet, hS0, mul_zero]
      have h2 : EM.det = M'.det := by rw [Matrix.det_mul, hEdet, one_mul]
      exact hM'det (h2.symm.trans h1)
    -- Step 4: apply induction hypothesis to `(S, W' ∘ Fin.succ)`.
    obtain ⟨π', L', U', hLU', hL'diag, hL'zero, hU'zero, hU'diag, hL'wt⟩ :=
      ih S (fun i ↦ W' i.succ) hSdet (fun i ↦ hW'pos i.succ)
    -- Lift `π'` to `Fin (N + 1)` fixing `0`, and assemble `π = τ ∘ lift π'`.
    let π_lift : Equiv.Perm (Fin (N + 1)) :=
      { toFun := Fin.cons 0 (fun i ↦ (π' i).succ)
        invFun := Fin.cons 0 (fun i ↦ (π'.symm i).succ)
        left_inv := fun a ↦ Fin.cases (by simp) (fun i ↦ by simp) a
        right_inv := fun a ↦ Fin.cases (by simp) (fun i ↦ by simp) a }
    let π : Equiv.Perm (Fin (N + 1)) := π_lift.trans τ
    let L : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
      Fin.cons (Fin.cons 1 0) (fun i ↦ Fin.cons (ℓ (π' i)) (L' i))
    let U : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
      Fin.cons (Fin.cons (M' 0 0) (fun j ↦ M' 0 j.succ)) (fun i ↦ Fin.cons 0 (U' i))
    refine ⟨π, L, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext a b
      rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i ↦ ?_) a
      · refine Fin.cases ?_ (fun j ↦ ?_) b
        · simp [π, π_lift, L, U, M']
        · simp [π, π_lift, L, U, M']
      · refine Fin.cases ?_ (fun j ↦ ?_) b
        · simp only [π, π_lift, Equiv.trans_apply, Equiv.coe_fn_mk, Fin.cons_succ, L, U,
            Fin.cons_zero, mul_zero, Finset.sum_const_zero, add_zero, ℓ]
          exact (div_mul_cancel₀ _ hM'00).symm
        · simp only [π, π_lift, Equiv.trans_apply, Equiv.coe_fn_mk, Fin.cons_succ, L, U,
            Fin.cons_zero]
          have hS_eq := congrFun (congrFun hLU' i) j
          simp only [Matrix.mul_apply, S] at hS_eq
          rw [← hS_eq]
          change M' (π' i).succ j.succ =
            ℓ (π' i) * M' 0 j.succ + (M' (π' i).succ j.succ - ℓ (π' i) * M' 0 j.succ)
          ring
    · intro a; refine Fin.cases (by simp [L]) (fun i ↦ by simp [L, hL'diag i]) a
    · intro a b hab
      refine Fin.cases (fun h ↦ ?_) (fun i h ↦ ?_) a hab
      · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt h)
        simp [L]
      · refine Fin.cases (fun h' ↦ (Fin.not_lt_zero _ h').elim) (fun j h' ↦ ?_) b h
        simp [L, hL'zero i j (Fin.succ_lt_succ_iff.mp h')]
    · intro a b hab
      refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun i h ↦ ?_) a hab
      refine Fin.cases (fun _ ↦ by simp [U]) (fun j h' ↦ ?_) b h
      simp [U, hU'zero i j (Fin.succ_lt_succ_iff.mp h')]
    · intro a; refine Fin.cases (by simpa [U] using hM'00) (fun i ↦ by simp [U, hU'diag i]) a
    · intro a j hja
      refine Fin.cases (fun h ↦ ?_) (fun i h ↦ ?_) a hja
      · have hj0 : j = 0 := le_antisymm h (Fin.zero_le j)
        subst hj0; simp [L]
      · refine Fin.cases (fun _ ↦ ?_) (fun r h' ↦ ?_) j h
        · simpa [π, π_lift, W', L] using hℓ_bound (π' i)
        · simpa [π, π_lift, W', L] using hL'wt i r (Fin.succ_le_succ_iff.mp h')

/-- **Weighted Row-Elimination Corollary**: from weighted partial pivoting LU, on the first `k + 1`
columns (`b ≤ k`), every permuted row `M (π a)` is a `K`-linear combination of the first `k + 1`
permuted rows `M (π i)` (`i ≤ k`) with coefficients `α a i` satisfying
`W (π a) * normAbs v₀ (α a i) ≤ (max 1 N) ^ (N + 1) * W (π i)`. -/
theorem exists_pivoted_elim_weighted {K : Type*} [Field K] [NumberField K]
    (v₀ : Place K) {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (W : Fin N → ℝ)
    (hMdet : M.det ≠ 0) (hWpos : ∀ a, 0 < W a) :
    ∃ π : Equiv.Perm (Fin N),
      ∀ k : Fin N, ∃ α : Fin N → Fin N → K,
        (∀ a b : Fin N, b ≤ k →
          M (π a) b = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ≤ k), α a i * M (π i) b) ∧
        (∀ a i : Fin N, i ≤ k →
          W (π a) * normAbs v₀ (α a i) ≤ (max 1 (N : ℝ)) ^ (N + 1) * W (π i)) := by
  classical
  obtain ⟨π, L, U, hLU, hLdiag, hLzero, hUzero, _, hLwt⟩ :=
    exists_pivoted_lu_weighted v₀ N M W hMdet hWpos
  -- Compute `B := L⁻¹` explicitly as a unit lower-triangular matrix.
  have hLdet : L.det = 1 := by
    have htri : L.IsLowerTriangular := fun a b hab ↦ hLzero a b hab
    rw [Matrix.det_of_isLowerTriangular L htri]
    exact Finset.prod_eq_one fun a _ ↦ hLdiag a
  let B : Matrix (Fin N) (Fin N) K := L⁻¹
  have hBL : B * L = 1 := Matrix.nonsing_inv_mul L (by rw [hLdet]; exact isUnit_one)
  have hLB : L * B = 1 := Matrix.mul_nonsing_inv L (by rw [hLdet]; exact isUnit_one)
  -- `B` is unit lower-triangular: prove `B a j = 0` for `a < j` and `B a a = 1` by strong
  -- induction on `a.1`.
  have hB_tri_nat : ∀ (m : ℕ) (hm : m < N),
      (∀ j : Fin N, (⟨m, hm⟩ : Fin N) < j → B ⟨m, hm⟩ j = 0) ∧
      B ⟨m, hm⟩ ⟨m, hm⟩ = 1 := by
    intro m
    refine Nat.strongRecOn m fun m ih hm ↦ ?_
    let a : Fin N := ⟨m, hm⟩
    have hrow (j : Fin N) : ∑ r : Fin N, L a r * B r j = if a = j then 1 else 0 := by
      have := congrFun (congrFun hLB a) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hupper (j : Fin N) (haj : a < j) : B a j = 0 := by
      have h1 := hrow j
      simp only [ne_of_lt haj, ↓reduceIte] at h1
      have hsum : ∑ r : Fin N, L a r * B r j = L a a * B a j := by
        refine Finset.sum_eq_single a (fun r _ hra ↦ ?_) (fun h ↦ (h (Finset.mem_univ a)).elim)
        rcases lt_or_gt_of_ne hra with hlt | hgt
        · rw [(ih r.1 hlt r.2).1 j (hlt.trans haj), mul_zero]
        · rw [hLzero a r hgt, zero_mul]
      rw [hsum, hLdiag a, one_mul] at h1
      exact h1
    have hdiag : B a a = 1 := by
      have h1 := hrow a
      simp only [↓reduceIte] at h1
      have hsum : ∑ r : Fin N, L a r * B r a = L a a * B a a := by
        refine Finset.sum_eq_single a (fun r _ hra ↦ ?_) (fun h ↦ (h (Finset.mem_univ a)).elim)
        rcases lt_or_gt_of_ne hra with hlt | hgt
        · rw [(ih r.1 hlt r.2).1 a hlt, mul_zero]
        · rw [hLzero a r hgt, zero_mul]
      rw [hsum, hLdiag a, one_mul] at h1
      exact h1
    exact ⟨hupper, hdiag⟩
  have hB_tri (a : Fin N) : (∀ j, a < j → B a j = 0) ∧ B a a = 1 := hB_tri_nat a.1 a.2
  -- Weighted bound on `B a j` by induction on `d = a.1 - j.1`:
  -- `W (π a) * normAbs v₀ (B a j) ≤ (max 1 N) ^ (a.1 - j.1) * W (π j)`.
  set C : ℝ := max 1 (N : ℝ)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hB_wt : ∀ d : ℕ, ∀ a j : Fin N, j ≤ a → a.1 - j.1 ≤ d →
      W (π a) * normAbs v₀ (B a j) ≤ C ^ d * W (π j) := by
    intro d
    induction d with
    | zero =>
      intro a j hja hd
      have haj : a = j := Fin.ext (by omega)
      subst haj
      simp [(hB_tri a).2]
    | succ d ih =>
      intro a j hja hd
      rcases eq_or_lt_of_le hja with rfl | hjlt
      · rw [(hB_tri j).2, map_one, mul_one]
        exact le_mul_of_one_le_left (hWpos (π j)).le (one_le_pow₀ hC1)
      · have h1 := congrFun (congrFun hLB a) j
        simp only [Matrix.mul_apply, Matrix.one_apply, ne_of_gt hjlt, ↓reduceIte] at h1
        let S_mid : Finset (Fin N) := Finset.univ.filter (fun m : Fin N ↦ j ≤ m ∧ m < a)
        have hsplit : B a j = -(∑ m ∈ S_mid, L a m * B m j) := by
          have hsum : ∑ m : Fin N, L a m * B m j = B a j + ∑ m ∈ S_mid, L a m * B m j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hLdiag a, one_mul]
            congr 1
            refine (Finset.sum_subset (fun m hm ↦ Finset.mem_erase.mpr
              ⟨ne_of_lt (Finset.mem_filter.mp hm).2.2, Finset.mem_univ m⟩) ?_).symm
            intro m hm hmS
            have hne : m ≠ a := (Finset.mem_erase.mp hm).1
            by_cases hma : m < a
            · have hmj : m < j := by
                by_contra hge
                exact hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, not_lt.mp hge, hma⟩)
              rw [(hB_tri m).1 j hmj, mul_zero]
            · rw [hLzero a m (lt_of_le_of_ne (not_lt.mp hma) hne.symm), zero_mul]
          rw [hsum] at h1
          exact eq_neg_of_add_eq_zero_left h1
        rw [hsplit, normAbs_neg]
        have hsum_le := normAbs_sum_le v₀ S_mid (fun m ↦ L a m * B m j)
        have hScard : (max 1 (S_mid.card : ℝ)) ≤ C := by
          refine max_le (le_max_left _ _) ?_
          exact (Nat.cast_le.mpr (S_mid.card_le_univ.trans_eq (Fintype.card_fin N))).trans
            (le_max_right _ _)
        have harch : placeArchFactor (max 1 (S_mid.card : ℝ)) v₀ ≤ C :=
          (placeArchFactor_le (le_max_left _ _) v₀).trans hScard
        calc W (π a) * normAbs v₀ (∑ m ∈ S_mid, L a m * B m j)
            ≤ W (π a) * (C * ⨆ m : S_mid, normAbs v₀ (L a m.1 * B m.1 j)) := by
              refine mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_right harch
                (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))) (hWpos _).le
          _ = C * ⨆ m : S_mid, W (π a) * normAbs v₀ (L a m.1 * B m.1 j) := by
              rw [← mul_assoc, mul_comm (W (π a)) C, mul_assoc,
                Real.mul_iSup_of_nonneg (hWpos _).le]
          _ ≤ C * (C ^ d * W (π j)) := by
              refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC1)
              refine Real.iSup_le (fun m ↦ ?_)
                (mul_nonneg (pow_nonneg (zero_le_one.trans hC1) _) (hWpos _).le)
              have hm := (Finset.mem_filter.mp m.2).2
              rw [map_mul, ← mul_assoc]
              calc (W (π a) * normAbs v₀ (L a m.1)) * normAbs v₀ (B m.1 j)
                  ≤ W (π m.1) * normAbs v₀ (B m.1 j) :=
                    mul_le_mul_of_nonneg_right (hLwt a m.1 hm.2.le) (normAbs_nonneg _ _)
                _ ≤ C ^ d * W (π j) := ih m.1 j hm.1 (by omega)
          _ = C ^ (d + 1) * W (π j) := by rw [pow_succ', mul_assoc]
  refine ⟨π, fun k ↦ ?_⟩
  let S_k : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i ≤ k)
  let α : Fin N → Fin N → K := fun a i ↦
    ∑ j ∈ S_k.filter (fun j : Fin N ↦ i ≤ j ∧ j ≤ a), L a j * B j i
  refine ⟨α, ?_, ?_⟩
  · intro a b hbk
    have hMab : M (π a) b = ∑ j ∈ S_k, L a j * U j b := by
      have h1 := congrFun (congrFun hLU a) b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply] at h1
      rw [h1]
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro j _ hj
      have hbj : b < j := lt_of_le_of_lt hbk
        (not_le.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      rw [hUzero j b hbj, mul_zero]
    have hUjb (j : Fin N) (hj : j ∈ S_k) : U j b = ∑ i ∈ S_k, B j i * M (π i) b := by
      have hBU : B * M.submatrix π id = U := by rw [hLU, ← Matrix.mul_assoc, hBL, Matrix.one_mul]
      have h1 := congrFun (congrFun hBU j) b
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h1
      rw [← h1]
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro i _ hi
      have hji : j < i := lt_of_le_of_lt (Finset.mem_filter.mp hj).2
        (not_le.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      rw [(hB_tri j).1 i hji, zero_mul]
    rw [hMab]
    calc ∑ j ∈ S_k, L a j * U j b
        = ∑ j ∈ S_k, L a j * ∑ i ∈ S_k, B j i * M (π i) b :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hUjb j hj]
      _ = ∑ j ∈ S_k, ∑ i ∈ S_k, (L a j * B j i) * M (π i) b := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ S_k, (∑ j ∈ S_k, L a j * B j i) * M (π i) b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ i ∈ S_k, α a i * M (π i) b := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          intro j hj hnot
          by_cases hij : i ≤ j
          · have haj : a < j := not_le.mp fun h ↦
              hnot (Finset.mem_filter.mpr ⟨hj, hij, h⟩)
            rw [hLzero a j haj, zero_mul]
          · rw [(hB_tri j).1 i (not_le.mp hij), mul_zero]
  · intro a i _
    let T_ai : Finset (Fin N) := S_k.filter (fun j : Fin N ↦ i ≤ j ∧ j ≤ a)
    have hsum_le := normAbs_sum_le v₀ T_ai (fun j ↦ L a j * B j i)
    have hTcard : max 1 (T_ai.card : ℝ) ≤ C :=
      max_le (le_max_left _ _)
        ((Nat.cast_le.mpr (T_ai.card_le_univ.trans_eq (Fintype.card_fin N))).trans
          (le_max_right _ _))
    have harch : placeArchFactor (max 1 (T_ai.card : ℝ)) v₀ ≤ C :=
      (placeArchFactor_le (le_max_left _ _) v₀).trans hTcard
    calc W (π a) * normAbs v₀ (α a i)
        ≤ W (π a) * (C * ⨆ j : T_ai, normAbs v₀ (L a j.1 * B j.1 i)) := by
          refine mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_right harch
            (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))) (hWpos _).le
      _ = C * ⨆ j : T_ai, W (π a) * normAbs v₀ (L a j.1 * B j.1 i) := by
          rw [← mul_assoc, mul_comm (W (π a)) C, mul_assoc, Real.mul_iSup_of_nonneg (hWpos _).le]
      _ ≤ C * (C ^ N * W (π i)) := by
          refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC1)
          refine Real.iSup_le (fun j ↦ ?_)
            (mul_nonneg (pow_nonneg (zero_le_one.trans hC1) _) (hWpos _).le)
          have hj := (Finset.mem_filter.mp j.2).2
          rw [map_mul, ← mul_assoc]
          calc (W (π a) * normAbs v₀ (L a j.1)) * normAbs v₀ (B j.1 i)
              ≤ W (π j.1) * normAbs v₀ (B j.1 i) :=
                mul_le_mul_of_nonneg_right (hLwt a j.1 hj.2) (normAbs_nonneg _ _)
            _ ≤ C ^ N * W (π i) := hB_wt N j.1 i hj.1 (by omega)
      _ = C ^ (N + 1) * W (π i) := by rw [pow_succ', mul_assoc]

end WeightedPartialPivoting

end NumberField

end
