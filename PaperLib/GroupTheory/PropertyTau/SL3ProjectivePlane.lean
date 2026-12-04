module

public import PaperLib.GroupTheory.PropertyTau.Family
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Plane Representations of `SL(3, ℤ)` and Elementary Transvection Generation

This module constructs the finite projective plane `ℙ²(𝔽_p)` over a prime field `𝔽_p = ZMod p`,
the unitary permutation representation of `SL(Fin 3, ℤ)` on `ℓ²(ℙ²(𝔽_p), ℂ)` and its diagonal
square `ℓ²(ℙ²(𝔽_p) × ℙ²(𝔽_p), ℂ)` factoring through the congruence subgroup family
`congruenceFamily (Fin 3)`, finite generation of `SL(Fin 3, ℤ)` by the six elementary
transvections `E_{ij}(1)` (`i ≠ j`), surjectivity of modulo-`p` reduction
`SL(Fin 3, ℤ) →* SL(Fin 3, ZMod p)`, `2`-transitivity of `SL(Fin 3, ℤ)` on `ℙ²(𝔽_p)`, and the
two-dimensional decomposition of the invariant subspace of `ℓ²(ℙ²(𝔽_p) × ℙ²(𝔽_p), ℂ)`.

## Main declarations

* `Matrix.SpecialLinearGroup.projPlaneZMod`, `Matrix.SpecialLinearGroup.card_projPlaneZMod`:
  the projective plane `ℙ²(ZMod p)` and its cardinality `p * (p + 1) + 1`.
* `Matrix.SpecialLinearGroup.projPlanePerm`, `Matrix.SpecialLinearGroup.projPlaneRep`,
  `Matrix.SpecialLinearGroup.isUnitary_projPlaneRep`,
  `Matrix.SpecialLinearGroup.factorsThroughFamily_projPlaneRep`:
  the congruence-level-`p` permutation action and unitary `ℓ²` representation of `SL(Fin 3, ℤ)`.
* `Matrix.SpecialLinearGroup.sl3TransvectionGenerators`,
  `Matrix.SpecialLinearGroup.closure_sl3TransvectionGenerators`,
  `Matrix.SpecialLinearGroup.map_intCast_zmod_three_surjective`:
  finite generation of `SL(Fin 3, ℤ)` by the six elementary transvections and surjectivity of
  reduction modulo a prime `p`.
* `Matrix.SpecialLinearGroup.projPlanePerm_twoTransitive`,
  `Matrix.SpecialLinearGroup.projPlaneDiagRep`,
  `Matrix.SpecialLinearGroup.diagVec`, `Matrix.SpecialLinearGroup.allOnesMatVec`,
  `Matrix.SpecialLinearGroup.invariants_projPlaneDiagRep`,
  `Matrix.SpecialLinearGroup.finrank_invariants_projPlaneDiagRep`:
  `2`-transitivity of `SL(Fin 3, ℤ)` on `ℙ²(ZMod p)` and characterization of the `2`-dimensional
  invariant subspace of the diagonal permutation representation on `ℓ²(ℙ²(ZMod p) × ℙ²(ZMod p), ℂ)`.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Matrix.SpecialLinearGroup

/-! ### 1. The projective plane over `𝔽_p` -/

/-- The projective plane `ℙ²(𝔽_p) = Projectivization (ZMod p) (Fin 3 → ZMod p)` over a prime field
`ZMod p`. -/
abbrev projPlaneZMod (p : ℕ) [Fact p.Prime] : Type :=
  Projectivization (ZMod p) (Fin 3 → ZMod p)

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.projPlaneZMod`. -/
theorem projPlaneZMod_def (p : ℕ) [Fact p.Prime] :
    projPlaneZMod p = Projectivization (ZMod p) (Fin 3 → ZMod p) :=
  rfl

/-- Scoped `Fintype` instance on `projPlaneZMod p`. -/
noncomputable scoped instance instFintypeProjPlaneZMod (p : ℕ) [Fact p.Prime] :
    Fintype (projPlaneZMod p) := by
  rw [projPlaneZMod_def]
  exact Fintype.ofFinite _

/-- Scoped `DecidableEq` instance on `projPlaneZMod p`. -/
noncomputable scoped instance instDecidableEqProjPlaneZMod (p : ℕ) [Fact p.Prime] :
    DecidableEq (projPlaneZMod p) :=
  Classical.decEq _

/-- The projective plane `ℙ²(ZMod p)` has cardinality `p * (p + 1) + 1 = p² + p + 1`. -/
theorem card_projPlaneZMod (p : ℕ) [Fact p.Prime] :
    Fintype.card (projPlaneZMod p) = p * (p + 1) + 1 := by
  rw [Fintype.card_eq_nat_card, projPlaneZMod_def]
  rw [Projectivization.card_of_finrank (k := ZMod p) (V := Fin 3 → ZMod p) (n := 3)
    (Module.finrank_fin_fun (ZMod p)), Nat.card_zmod]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  ring

/-- The projective plane `ℙ²(ZMod p)` contains at least two distinct points. -/
theorem exists_ne_projPlaneZMod (p : ℕ) [Fact p.Prime] :
    ∃ x y : projPlaneZMod p, x ≠ y := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : 1 < Fintype.card (projPlaneZMod p) := by
    rw [card_projPlaneZMod]
    nlinarith
  exact Fintype.exists_pair_of_one_lt_card hcard

/-! ### 2. Unitary permutation representations on `ℓ²` of finite sets -/

private noncomputable def lpPermLinearIsometry {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    lp (fun _ : α ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : α ↦ ℂ) 2 where
  toFun ξ := ⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩
  map_add' ξ η := by ext x; rfl
  map_smul' c ξ := by ext x; rfl
  norm_map' ξ := by
    change ‖(⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩ : lp (fun _ : α ↦ ℂ) 2)‖ = ‖ξ‖
    have hsq : ‖(⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩ : lp (fun _ : α ↦ ℂ) 2)‖ ^ 2 = ‖ξ‖ ^ 2 := by
      have h1 := lp.inner_eq_tsum (𝕜 := ℂ)
        (⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩ : lp (fun _ : α ↦ ℂ) 2)
        ⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩
      have h2 := lp.inner_eq_tsum (𝕜 := ℂ) ξ ξ
      simp only [inner_self_eq_norm_sq_to_K, tsum_fintype] at h1 h2
      change (‖(⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩ : lp (fun _ : α ↦ ℂ) 2)‖ ^ 2 : ℂ) =
        ∑ i : α, (‖ξ (σ⁻¹ i)‖ ^ 2 : ℂ) at h1
      have hsum :
          (∑ x : α, (‖ξ (σ⁻¹ x)‖ ^ 2 : ℂ)) = ∑ x : α, (‖ξ x‖ ^ 2 : ℂ) :=
        Equiv.sum_comp σ.symm fun x ↦ (‖ξ x‖ ^ 2 : ℂ)
      have hcast :
          ((‖(⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩ : lp (fun _ : α ↦ ℂ) 2)‖ ^ 2 : ℝ) : ℂ) =
            ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        exact h1.trans (hsum.trans h2.symm)
      exact Complex.ofReal_injective hcast
    nlinarith [norm_nonneg (⟨fun x ↦ ξ (σ⁻¹ x), Memℓp.all _⟩ : lp (fun _ : α ↦ ℂ) 2),
      norm_nonneg ξ]

private noncomputable def lpPermRep {G α : Type*} [Group G] [Fintype α]
    (φ : G →* Equiv.Perm α) :
    ContRepresentation ℂ G (lp (fun _ : α ↦ ℂ) 2) :=
  .ofMonoidHom
    { toFun g := (lpPermLinearIsometry (φ g)).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun ξ ↦ by
        ext x
        change ξ ((φ 1)⁻¹ x) = ξ x
        rw [map_one]
        rfl
      map_mul' g h := ContinuousLinearMap.ext fun ξ ↦ by
        ext x
        change ξ ((φ (g * h))⁻¹ x) = ξ ((φ h)⁻¹ ((φ g)⁻¹ x))
        rw [map_mul]
        rfl }

private theorem lpPermRep_apply {G α : Type*} [Group G] [Fintype α]
    (φ : G →* Equiv.Perm α) (g : G) (ξ : lp (fun _ : α ↦ ℂ) 2) (x : α) :
    lpPermRep φ g ξ x = ξ ((φ g)⁻¹ x) := by
  dsimp only [lpPermRep, lpPermLinearIsometry]
  rfl

private theorem lpPermRep_isUnitary {G α : Type*} [Group G] [Fintype α]
    (φ : G →* Equiv.Perm α) :
    (lpPermRep φ).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g ξ
  dsimp only [lpPermRep]
  exact (lpPermLinearIsometry (φ g)).norm_map ξ

private theorem lpPermRep_factorsThrough_congruenceFamily
    {α : Type*} [Fintype α] (p : ℕ) [Fact p.Prime]
    (φ : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Equiv.Perm α)
    (hker : principalCongruenceSubgroupZMod (Fin 3) p ≤ φ.ker) :
    (lpPermRep φ).FactorsThroughFamily (congruenceFamily (Fin 3)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ContRepresentation.FactorsThroughFamily.of_forall_mem_eq
    (principalCongruenceSubgroupZMod_mem_congruenceFamily p) inferInstance fun h hh ξ ↦ ?_
  ext x
  rw [lpPermRep_apply, MonoidHom.mem_ker.mp (hker hh), inv_one, Equiv.Perm.coe_one, id]

/-! ### 3. Action and unitary `ℓ²` representation of `SL(3, ℤ)` on `ℙ²(ZMod p)` -/

/-- The permutation action of `SL(Fin 3, ℤ)` on `projPlaneZMod p` induced by entrywise reduction
modulo `p`. -/
@[expose] def projPlanePerm (p : ℕ) [Fact p.Prime] :
    Matrix.SpecialLinearGroup (Fin 3) ℤ →* Equiv.Perm (projPlaneZMod p) :=
  (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
    (Projectivization (ZMod p) (Fin 3 → ZMod p))).comp
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)))

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.projPlanePerm`. -/
theorem projPlanePerm_def (p : ℕ) [Fact p.Prime] :
    projPlanePerm p =
      (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
        (Projectivization (ZMod p) (Fin 3 → ZMod p))).comp
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))) :=
  rfl

/-- Evaluation of `projPlanePerm p g` on a point of `projPlaneZMod p`. -/
theorem projPlanePerm_apply (p : ℕ) [Fact p.Prime]
    (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) (x : projPlaneZMod p) :
    projPlanePerm p g x =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) •
        (x : Projectivization (ZMod p) (Fin 3 → ZMod p)) :=
  rfl

/-- The principal congruence subgroup `Γ(p)` acts trivially on `projPlaneZMod p`. -/
theorem principalCongruenceSubgroupZMod_le_ker_projPlanePerm (p : ℕ) [Fact p.Prime] :
    principalCongruenceSubgroupZMod (Fin 3) p ≤ (projPlanePerm p).ker := by
  intro g hg
  rw [projPlanePerm_def, MonoidHom.mem_ker, MonoidHom.comp_apply]
  rw [principalCongruenceSubgroupZMod_def, MonoidHom.mem_ker] at hg
  rw [hg, map_one]

/-- The unitary permutation representation of `SL(Fin 3, ℤ)` on `ℓ²(projPlaneZMod p, ℂ)`. -/
noncomputable def projPlaneRep (p : ℕ) [Fact p.Prime] :
    ContRepresentation ℂ (Matrix.SpecialLinearGroup (Fin 3) ℤ)
      (lp (fun _ : projPlaneZMod p ↦ ℂ) 2) :=
  lpPermRep (projPlanePerm p)

/-- Coordinate evaluation of `projPlaneRep p g ξ`. -/
@[simp]
theorem projPlaneRep_apply (p : ℕ) [Fact p.Prime]
    (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) (ξ : lp (fun _ : projPlaneZMod p ↦ ℂ) 2)
    (x : projPlaneZMod p) :
    projPlaneRep p g ξ x = ξ ((projPlanePerm p g)⁻¹ x) := by
  dsimp only [projPlaneRep]
  exact lpPermRep_apply _ _ _ _

/-- The projective plane representation `projPlaneRep p` is unitary. -/
theorem isUnitary_projPlaneRep (p : ℕ) [Fact p.Prime] :
    (projPlaneRep p).IsUnitary :=
  lpPermRep_isUnitary (projPlanePerm p)

/-- `projPlaneRep p` factors through the congruence subgroup family `congruenceFamily (Fin 3)`. -/
theorem factorsThroughFamily_projPlaneRep (p : ℕ) [Fact p.Prime] :
    (projPlaneRep p).FactorsThroughFamily (congruenceFamily (Fin 3)) :=
  lpPermRep_factorsThrough_congruenceFamily p (projPlanePerm p)
    (principalCongruenceSubgroupZMod_le_ker_projPlanePerm p)

/-! ### 4. Finite generation of `SL(3, ℤ)` by elementary transvections -/

/-- The six elementary transvection generators `transvection hij 1` (`i ≠ j`) of
`SL(Fin 3, ℤ)`. -/
@[expose] def sl3TransvectionGenerators : Finset (Matrix.SpecialLinearGroup (Fin 3) ℤ) :=
  Finset.univ.biUnion fun i : Fin 3 ↦
    Finset.univ.biUnion fun j : Fin 3 ↦
      if hij : i ≠ j then {transvection hij (1 : ℤ)} else ∅

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.sl3TransvectionGenerators`. -/
theorem sl3TransvectionGenerators_def :
    sl3TransvectionGenerators =
      Finset.univ.biUnion fun i : Fin 3 ↦
        Finset.univ.biUnion fun j : Fin 3 ↦
          if hij : i ≠ j then {transvection hij (1 : ℤ)} else ∅ :=
  rfl

/-- Membership characterization for `sl3TransvectionGenerators`. -/
theorem mem_sl3TransvectionGenerators_iff (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    g ∈ sl3TransvectionGenerators ↔
      ∃ (i j : Fin 3) (hij : i ≠ j), g = transvection hij (1 : ℤ) := by
  simp only [sl3TransvectionGenerators, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    split_ifs at h with hij
    · rw [Finset.mem_singleton] at h; exact ⟨i, j, hij, h⟩
    · simp at h
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨i, j, by simp [hij]⟩

private theorem transvection_zpow_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (b : ℤ) :
    transvection hij b = (transvection hij (1 : ℤ)) ^ b := by
  have hnat : ∀ n : ℕ, transvection hij (n : ℤ) = (transvection hij (1 : ℤ)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_comm, transvection_add, ih, pow_succ']
  cases b with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat n
  | negSucc n =>
    rw [zpow_negSucc, Int.negSucc_eq, ← transvection_inv, ← hnat (n + 1)]
    congr 1

/-- Every integer elementary transvection `transvection hij b` (`i ≠ j`) lies in the subgroup
generated by `sl3TransvectionGenerators`. -/
theorem transvection_mem_closure_sl3TransvectionGenerators
    {i j : Fin 3} (hij : i ≠ j) (b : ℤ) :
    transvection hij b ∈
      Subgroup.closure (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ)) := by
  rw [transvection_zpow_int hij b]
  exact Subgroup.zpow_mem _
    (Subgroup.subset_closure (mem_sl3TransvectionGenerators_iff _ |>.mpr ⟨i, j, hij, rfl⟩)) b

private noncomputable def slSwap {R : Type*} [CommRing R]
    {i j : Fin 3} (hij : i ≠ j) : Matrix.SpecialLinearGroup (Fin 3) R :=
  transvection hij 1 * transvection hij.symm (-1) * transvection hij 1

private theorem slSwap_mem_closure {i j : Fin 3} (hij : i ≠ j) :
    slSwap (R := ℤ) hij ∈
      Subgroup.closure (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ)) :=
  Subgroup.mul_mem _
    (Subgroup.mul_mem _ (transvection_mem_closure_sl3TransvectionGenerators hij 1)
      (transvection_mem_closure_sl3TransvectionGenerators hij.symm (-1)))
    (transvection_mem_closure_sl3TransvectionGenerators hij 1)

private theorem transvection_mul_entry {R : Type*} [CommRing R]
    {i j : Fin 3} (hij : i ≠ j) (c : R) (g : Matrix.SpecialLinearGroup (Fin 3) R)
    (a b : Fin 3) :
    ((transvection hij c * g : Matrix.SpecialLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) a b =
      if a = i then g i b + c * g j b else g a b := by
  rw [coe_mul, transvection_coe]
  split_ifs with ha
  · subst ha; exact Matrix.transvection_mul_apply_same a j b c g.1
  · exact Matrix.transvection_mul_apply_of_ne i j a b ha c g.1

private theorem mul_transvection_entry {R : Type*} [CommRing R]
    {i j : Fin 3} (hij : i ≠ j) (c : R) (g : Matrix.SpecialLinearGroup (Fin 3) R)
    (a b : Fin 3) :
    ((g * transvection hij c : Matrix.SpecialLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) a b =
      if b = j then g a j + c * g a i else g a b := by
  rw [coe_mul, transvection_coe]
  split_ifs with hb
  · subst hb; exact Matrix.mul_transvection_apply_same i b a c g.1
  · exact Matrix.mul_transvection_apply_of_ne i j a b hb c g.1

private theorem slSwap01_mul_col0 {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 3) R) :
    (slSwap (R := R) (by decide : (0 : Fin 3) ≠ 1) * g) 0 0 = g 1 0 ∧
      (slSwap (R := R) (by decide : (0 : Fin 3) ≠ 1) * g) 1 0 = -g 0 0 ∧
      (slSwap (R := R) (by decide : (0 : Fin 3) ≠ 1) * g) 2 0 = g 2 0 := by
  simp only [slSwap, mul_assoc, transvection_mul_entry]
  refine ⟨?_, ?_, ?_⟩ <;> simp

private theorem slSwap02_mul_col0 {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 3) R) :
    (slSwap (R := R) (by decide : (0 : Fin 3) ≠ 2) * g) 0 0 = g 2 0 ∧
      (slSwap (R := R) (by decide : (0 : Fin 3) ≠ 2) * g) 1 0 = g 1 0 ∧
      (slSwap (R := R) (by decide : (0 : Fin 3) ≠ 2) * g) 2 0 = -g 0 0 := by
  simp only [slSwap, mul_assoc, transvection_mul_entry]
  refine ⟨?_, ?_, ?_⟩ <;> simp

private theorem slSwap12_mul_col1 {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 3) R) :
    (slSwap (R := R) (by decide : (1 : Fin 3) ≠ 2) * g) 0 1 = g 0 1 ∧
      (slSwap (R := R) (by decide : (1 : Fin 3) ≠ 2) * g) 1 1 = g 2 1 ∧
      (slSwap (R := R) (by decide : (1 : Fin 3) ≠ 2) * g) 2 1 = -g 1 1 := by
  simp only [slSwap, mul_assoc, transvection_mul_entry]
  refine ⟨?_, ?_, ?_⟩ <;> simp

private theorem natAbs_sub_ediv_mul_lt (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    (x - (x / y) * y).natAbs < y.natAbs := by
  have hmod : x - (x / y) * y = x % y := by
    linarith [Int.mul_ediv_add_emod x y]
  have h1 := Int.emod_lt x hy
  have h2 := Int.emod_nonneg x hy
  rw [hmod]
  omega

private theorem det_fin_three_eq {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 1 0 * (M 0 1 * M 2 2 - M 0 2 * M 2 1) +
      M 2 0 * (M 0 1 * M 1 2 - M 0 2 * M 1 1) := by
  rw [Matrix.det_fin_three]
  ring

private theorem col0_not_all_zero {R : Type*} [CommRing R] [Nontrivial R]
    (g : Matrix.SpecialLinearGroup (Fin 3) R) :
    ¬ (g 0 0 = 0 ∧ g 1 0 = 0 ∧ g 2 0 = 0) := by
  rintro ⟨h0, h1, h2⟩
  have hdet : (g : Matrix (Fin 3) (Fin 3) R).det = 1 := g.2
  rw [det_fin_three_eq] at hdet
  change g 0 0 * _ - g 1 0 * _ + g 2 0 * _ = 1 at hdet
  rw [h0, h1, h2] at hdet
  simp at hdet

private theorem col1_bottom_not_all_zero {R : Type*} [CommRing R] [Nontrivial R]
    {g : Matrix.SpecialLinearGroup (Fin 3) R} (hg0 : g 0 0 = 1) (hg1 : g 1 0 = 0)
    (hg2 : g 2 0 = 0) :
    ¬ (g 1 1 = 0 ∧ g 2 1 = 0) := by
  rintro ⟨h11, h21⟩
  have hdet : (g : Matrix (Fin 3) (Fin 3) R).det = 1 := g.2
  rw [det_fin_three_eq] at hdet
  change g 0 0 * (g 1 1 * g 2 2 - g 1 2 * g 2 1) - g 1 0 * _ + g 2 0 * _ = 1 at hdet
  rw [hg0, hg1, hg2, h11, h21] at hdet
  simp at hdet

private theorem reduce_col0_int (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
    ∃ u ∈ Subgroup.closure
        (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ)),
      (u * g) 0 0 = 1 ∧ (u * g) 1 0 = 0 ∧ (u * g) 2 0 = 0 := by
  let H := Subgroup.closure
    (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ))
  suffices hmain : ∀ n : ℕ, ∀ g : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      (g 0 0).natAbs + (g 1 0).natAbs + (g 2 0).natAbs = n →
      ∃ u ∈ H, (u * g) 0 0 = 1 ∧ (u * g) 1 0 = 0 ∧ (u * g) 2 0 = 0 from
    hmain _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnonzero : ∀ g : Matrix.SpecialLinearGroup (Fin 3) ℤ,
        (g 0 0).natAbs + (g 1 0).natAbs + (g 2 0).natAbs = n → g 0 0 ≠ 0 →
        ∃ u ∈ H, (u * g) 0 0 = 1 ∧ (u * g) 1 0 = 0 ∧ (u * g) 2 0 = 0 := by
      intro g hn h00
      have hstep (v : Matrix.SpecialLinearGroup (Fin 3) ℤ) (hv : v ∈ H)
          (hdec : ((v * g) 0 0).natAbs + ((v * g) 1 0).natAbs + ((v * g) 2 0).natAbs < n) :
          ∃ u ∈ H, (u * g) 0 0 = 1 ∧ (u * g) 1 0 = 0 ∧ (u * g) 2 0 = 0 := by
        obtain ⟨u', hu', h0, h1, h2⟩ := ih _ hdec (v * g) rfl
        exact ⟨u' * v, H.mul_mem hu' hv, by simpa [mul_assoc] using h0,
          by simpa [mul_assoc] using h1, by simpa [mul_assoc] using h2⟩
      by_cases h10 : g 1 0 = 0
      · by_cases h20 : g 2 0 = 0
        · have hdet : (g : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := g.2
          rw [det_fin_three_eq] at hdet
          change g 0 0 * (g 1 1 * g 2 2 - g 1 2 * g 2 1) - g 1 0 * _ + g 2 0 * _ = 1 at hdet
          rw [h10, h20, zero_mul, zero_mul, sub_zero, add_zero] at hdet
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨hg0, _⟩ | ⟨hg0, _⟩
          · exact ⟨1, H.one_mem, by simpa using hg0, by simpa using h10, by simpa using h20⟩
          · let s01 := slSwap (R := ℤ) (by decide : (0 : Fin 3) ≠ 1)
            refine ⟨s01 * s01, H.mul_mem (slSwap_mem_closure _) (slSwap_mem_closure _), ?_, ?_, ?_⟩
            · have hs1 := slSwap01_mul_col0 (s01 * g)
              have hs2 := slSwap01_mul_col0 g
              rw [mul_assoc, hs1.1, hs2.2.1, hg0]; norm_num
            · have hs1 := slSwap01_mul_col0 (s01 * g)
              have hs2 := slSwap01_mul_col0 g
              rw [mul_assoc, hs1.2.1, hs2.1, h10, neg_zero]
            · have hs1 := slSwap01_mul_col0 (s01 * g)
              have hs2 := slSwap01_mul_col0 g
              rw [mul_assoc, hs1.2.2, hs2.2.2, h20]
        · by_cases hle : (g 0 0).natAbs ≤ (g 2 0).natAbs
          · let q : ℤ := g 2 0 / g 0 0
            let t20 := transvection (by decide : (2 : Fin 3) ≠ 0) (-q)
            refine hstep t20 (transvection_mem_closure_sl3TransvectionGenerators _ _) ?_
            have e0 : (t20 * g) 0 0 = g 0 0 := by rw [transvection_mul_entry]; simp
            have e1 : (t20 * g) 1 0 = g 1 0 := by rw [transvection_mul_entry]; simp
            have e2 : (t20 * g) 2 0 = g 2 0 - q * g 0 0 := by
              rw [transvection_mul_entry]; simp only [↓reduceIte]; ring
            have hlt : (g 2 0 - q * g 0 0).natAbs < (g 2 0).natAbs :=
              (natAbs_sub_ediv_mul_lt (g 2 0) h00).trans_le hle
            rw [e0, e1, e2, ← hn]
            omega
          · let s02 := slSwap (R := ℤ) (by decide : (0 : Fin 3) ≠ 2)
            have hs02_col := slSwap02_mul_col0 g
            let q : ℤ := (-(g 0 0)) / (g 2 0)
            let t20 := transvection (by decide : (2 : Fin 3) ≠ 0) (-q)
            refine hstep (t20 * s02)
              (H.mul_mem (transvection_mem_closure_sl3TransvectionGenerators _ _)
                (slSwap_mem_closure _)) ?_
            have e0 : (t20 * s02 * g) 0 0 = g 2 0 := by
              rw [mul_assoc, transvection_mul_entry]; simp [s02, hs02_col.1]
            have e1 : (t20 * s02 * g) 1 0 = g 1 0 := by
              rw [mul_assoc, transvection_mul_entry]; simp [s02, hs02_col.2.1]
            have e2 : (t20 * s02 * g) 2 0 = -g 0 0 - q * g 2 0 := by
              rw [mul_assoc, transvection_mul_entry]
              simp only [↓reduceIte, s02, hs02_col.2.2, hs02_col.1]; ring
            have hlt : (-g 0 0 - q * g 2 0).natAbs < (g 0 0).natAbs :=
              (natAbs_sub_ediv_mul_lt (-(g 0 0)) h20).trans (by omega)
            rw [e0, e1, e2, ← hn]
            omega
      · by_cases hle : (g 0 0).natAbs ≤ (g 1 0).natAbs
        · let q : ℤ := g 1 0 / g 0 0
          let t10 := transvection (by decide : (1 : Fin 3) ≠ 0) (-q)
          refine hstep t10 (transvection_mem_closure_sl3TransvectionGenerators _ _) ?_
          have e0 : (t10 * g) 0 0 = g 0 0 := by rw [transvection_mul_entry]; simp
          have e1 : (t10 * g) 1 0 = g 1 0 - q * g 0 0 := by
            rw [transvection_mul_entry]; simp only [↓reduceIte]; ring
          have e2 : (t10 * g) 2 0 = g 2 0 := by rw [transvection_mul_entry]; simp
          have hlt : (g 1 0 - q * g 0 0).natAbs < (g 1 0).natAbs :=
            (natAbs_sub_ediv_mul_lt (g 1 0) h00).trans_le hle
          rw [e0, e1, e2, ← hn]
          omega
        · let s01 := slSwap (R := ℤ) (by decide : (0 : Fin 3) ≠ 1)
          have hs01_col := slSwap01_mul_col0 g
          let q : ℤ := (-(g 0 0)) / (g 1 0)
          let t10 := transvection (by decide : (1 : Fin 3) ≠ 0) (-q)
          refine hstep (t10 * s01)
            (H.mul_mem (transvection_mem_closure_sl3TransvectionGenerators _ _)
              (slSwap_mem_closure _)) ?_
          have e0 : (t10 * s01 * g) 0 0 = g 1 0 := by
            rw [mul_assoc, transvection_mul_entry]; simp [s01, hs01_col.1]
          have e1 : (t10 * s01 * g) 1 0 = -g 0 0 - q * g 1 0 := by
            rw [mul_assoc, transvection_mul_entry]
            simp only [↓reduceIte, s01, hs01_col.2.1, hs01_col.1]; ring
          have e2 : (t10 * s01 * g) 2 0 = g 2 0 := by
            rw [mul_assoc, transvection_mul_entry]; simp [s01, hs01_col.2.2]
          have hlt : (-g 0 0 - q * g 1 0).natAbs < (g 0 0).natAbs :=
            (natAbs_sub_ediv_mul_lt (-(g 0 0)) h10).trans (by omega)
          rw [e0, e1, e2, ← hn]
          omega
    intro g hn
    by_cases h00 : g 0 0 = 0
    · by_cases h10 : g 1 0 = 0
      · have h20 : g 2 0 ≠ 0 := fun h20 ↦ col0_not_all_zero g ⟨h00, h10, h20⟩
        let s02 := slSwap (R := ℤ) (by decide : (0 : Fin 3) ≠ 2)
        have hs02_col := slSwap02_mul_col0 g
        have hsum :
            ((s02 * g) 0 0).natAbs + ((s02 * g) 1 0).natAbs + ((s02 * g) 2 0).natAbs = n := by
          rw [hs02_col.1, hs02_col.2.1, hs02_col.2.2, ← hn]; simp; omega
        obtain ⟨u', hu', h0, h1, h2⟩ := hnonzero (s02 * g) hsum (hs02_col.1 ▸ h20)
        exact ⟨u' * s02, H.mul_mem hu' (slSwap_mem_closure _),
          by simpa [mul_assoc] using h0, by simpa [mul_assoc] using h1,
          by simpa [mul_assoc] using h2⟩
      · let s01 := slSwap (R := ℤ) (by decide : (0 : Fin 3) ≠ 1)
        have hs01_col := slSwap01_mul_col0 g
        have hsum :
            ((s01 * g) 0 0).natAbs + ((s01 * g) 1 0).natAbs + ((s01 * g) 2 0).natAbs = n := by
          rw [hs01_col.1, hs01_col.2.1, hs01_col.2.2, ← hn]; simp; omega
        obtain ⟨u', hu', h0, h1, h2⟩ := hnonzero (s01 * g) hsum (hs01_col.1 ▸ h10)
        exact ⟨u' * s01, H.mul_mem hu' (slSwap_mem_closure _),
          by simpa [mul_assoc] using h0, by simpa [mul_assoc] using h1,
          by simpa [mul_assoc] using h2⟩
    · exact hnonzero g hn h00

private theorem reduce_bottom_right_int (g : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (hg00 : g 0 0 = 1) (hg10 : g 1 0 = 0) (hg20 : g 2 0 = 0)
    (hg01 : g 0 1 = 0) (hg02 : g 0 2 = 0) :
    g ∈ Subgroup.closure
      (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ)) := by
  let H := Subgroup.closure
    (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ))
  suffices hmain : ∀ n : ℕ, ∀ g : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      g 0 0 = 1 → g 1 0 = 0 → g 2 0 = 0 → g 0 1 = 0 → g 0 2 = 0 →
      (g 1 1).natAbs + (g 2 1).natAbs = n → g ∈ H from
    hmain _ g hg00 hg10 hg20 hg01 hg02 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnonzero : ∀ g : Matrix.SpecialLinearGroup (Fin 3) ℤ,
        g 0 0 = 1 → g 1 0 = 0 → g 2 0 = 0 → g 0 1 = 0 → g 0 2 = 0 →
        (g 1 1).natAbs + (g 2 1).natAbs = n → g 1 1 ≠ 0 → g ∈ H := by
      intro g hg00 hg10 hg20 hg01 hg02 hn h11
      have hstep (v : Matrix.SpecialLinearGroup (Fin 3) ℤ) (hv : v ∈ H)
          (h00' : (v * g) 0 0 = 1) (h10' : (v * g) 1 0 = 0) (h20' : (v * g) 2 0 = 0)
          (h01' : (v * g) 0 1 = 0) (h02' : (v * g) 0 2 = 0)
          (hdec : ((v * g) 1 1).natAbs + ((v * g) 2 1).natAbs < n) :
          g ∈ H := by
        have hmem := ih _ hdec (v * g) h00' h10' h20' h01' h02' rfl
        exact (by simp : g = v⁻¹ * (v * g)) ▸ H.mul_mem (H.inv_mem hv) hmem
      by_cases h21 : g 2 1 = 0
      · have hdet : (g : Matrix (Fin 3) (Fin 3) ℤ).det = 1 := g.2
        rw [det_fin_three_eq] at hdet
        change g 0 0 * (g 1 1 * g 2 2 - g 1 2 * g 2 1) - g 1 0 * _ + g 2 0 * _ = 1 at hdet
        rw [hg00, hg10, hg20, h21] at hdet
        simp only [one_mul, mul_zero, sub_zero, zero_mul, add_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨hg11, hg22⟩ | ⟨hg11, hg22⟩
        · let t12 := transvection (by decide : (1 : Fin 3) ≠ 2) (-g 1 2)
          have hmul : g * t12 = 1 := by
            ext i j
            rw [mul_transvection_entry]
            fin_cases i <;> fin_cases j <;>
              simp [hg00, hg01, hg02, hg10, hg11, hg20, h21, hg22]
          have ht12 := transvection_mem_closure_sl3TransvectionGenerators
            (by decide : (1 : Fin 3) ≠ 2) (-g 1 2)
          exact (mul_inv_cancel_right g t12).symm ▸
            H.mul_mem (hmul ▸ H.one_mem) (H.inv_mem ht12)
        · let s12 := slSwap (R := ℤ) (by decide : (1 : Fin 3) ≠ 2)
          have hs12_mem : s12 * s12 ∈ H :=
            H.mul_mem (slSwap_mem_closure _) (slSwap_mem_closure _)
          let g' := s12 * s12 * g
          have hg'_entries : g' 0 0 = 1 ∧ g' 1 0 = 0 ∧ g' 2 0 = 0 ∧
              g' 0 1 = 0 ∧ g' 0 2 = 0 ∧ g' 1 1 = 1 ∧ g' 2 1 = 0 ∧ g' 2 2 = 1 := by
            simp only [g', s12, slSwap, mul_assoc, transvection_mul_entry]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [hg00, hg01, hg02, hg10, hg11, hg20, h21, hg22]
          let t12 := transvection (by decide : (1 : Fin 3) ≠ 2) (-g' 1 2)
          have hmul : g' * t12 = 1 := by
            ext i j
            rw [mul_transvection_entry]
            fin_cases i <;> fin_cases j <;> simp [hg'_entries]
          have ht12 := transvection_mem_closure_sl3TransvectionGenerators
            (by decide : (1 : Fin 3) ≠ 2) (-g' 1 2)
          have hg'_mem : g' ∈ H :=
            (mul_inv_cancel_right g' t12).symm ▸
              H.mul_mem (hmul ▸ H.one_mem) (H.inv_mem ht12)
          exact (by simp [g', mul_assoc] : g = (s12 * s12)⁻¹ * g') ▸
            H.mul_mem (H.inv_mem hs12_mem) hg'_mem
      · by_cases hle : (g 1 1).natAbs ≤ (g 2 1).natAbs
        · let q : ℤ := g 2 1 / g 1 1
          let t21 := transvection (by decide : (2 : Fin 3) ≠ 1) (-q)
          refine hstep t21 (transvection_mem_closure_sl3TransvectionGenerators _ _)
            (by rw [transvection_mul_entry]; simp [hg00])
            (by rw [transvection_mul_entry]; simp [hg10])
            (by rw [transvection_mul_entry]; simp [hg20, hg10])
            (by rw [transvection_mul_entry]; simp [hg01])
            (by rw [transvection_mul_entry]; simp [hg02]) ?_
          have e11 : (t21 * g) 1 1 = g 1 1 := by rw [transvection_mul_entry]; simp
          have e21 : (t21 * g) 2 1 = g 2 1 - q * g 1 1 := by
            rw [transvection_mul_entry]; simp only [↓reduceIte]; ring
          have hlt : (g 2 1 - q * g 1 1).natAbs < (g 2 1).natAbs :=
            (natAbs_sub_ediv_mul_lt (g 2 1) h11).trans_le hle
          rw [e11, e21, ← hn]
          omega
        · let s12 := slSwap (R := ℤ) (by decide : (1 : Fin 3) ≠ 2)
          have hs12_col1 := slSwap12_mul_col1 g
          let q : ℤ := (-(g 1 1)) / (g 2 1)
          let t21 := transvection (by decide : (2 : Fin 3) ≠ 1) (-q)
          have hrow0 : ∀ b, (s12 * g) 0 b = g 0 b := fun b ↦ by
            simp only [s12, slSwap, mul_assoc, transvection_mul_entry]; simp
          have hcol0 : ∀ a, (s12 * g) a 0 = g a 0 := fun a ↦ by
            simp only [s12, slSwap, mul_assoc, transvection_mul_entry]
            fin_cases a <;> simp [hg00, hg10, hg20]
          refine hstep (t21 * s12)
            (H.mul_mem (transvection_mem_closure_sl3TransvectionGenerators _ _)
              (slSwap_mem_closure _))
            (by rw [mul_assoc, transvection_mul_entry]; simp [hcol0 0, hg00])
            (by rw [mul_assoc, transvection_mul_entry]; simp [hcol0 1, hg10])
            (by rw [mul_assoc, transvection_mul_entry]; simp [hcol0 2, hcol0 1, hg10, hg20])
            (by rw [mul_assoc, transvection_mul_entry]; simp [hrow0 1, hg01])
            (by rw [mul_assoc, transvection_mul_entry]; simp [hrow0 2, hg02]) ?_
          have e11 : (t21 * s12 * g) 1 1 = g 2 1 := by
            rw [mul_assoc, transvection_mul_entry]; simp [s12, hs12_col1.2.1]
          have e21 : (t21 * s12 * g) 2 1 = -g 1 1 - q * g 2 1 := by
            rw [mul_assoc, transvection_mul_entry]
            simp only [↓reduceIte, s12, hs12_col1.2.2, hs12_col1.2.1]; ring
          have hlt : (-g 1 1 - q * g 2 1).natAbs < (g 1 1).natAbs :=
            (natAbs_sub_ediv_mul_lt (-(g 1 1)) h21).trans (by omega)
          rw [e11, e21, ← hn]
          omega
    intro g hg00 hg10 hg20 hg01 hg02 hn
    by_cases h11 : g 1 1 = 0
    · have h21 : g 2 1 ≠ 0 := fun h21 ↦ col1_bottom_not_all_zero hg00 hg10 hg20 ⟨h11, h21⟩
      let s12 := slSwap (R := ℤ) (by decide : (1 : Fin 3) ≠ 2)
      have hs12_col1 := slSwap12_mul_col1 g
      have hrow0 : ∀ b, (s12 * g) 0 b = g 0 b := fun b ↦ by
        simp only [s12, slSwap, mul_assoc, transvection_mul_entry]; simp
      have hcol0 : ∀ a, (s12 * g) a 0 = g a 0 := fun a ↦ by
        simp only [s12, slSwap, mul_assoc, transvection_mul_entry]
        fin_cases a <;> simp [hg00, hg10, hg20]
      have hsum : ((s12 * g) 1 1).natAbs + ((s12 * g) 2 1).natAbs = n := by
        rw [hs12_col1.2.1, hs12_col1.2.2, ← hn]; simp; omega
      have hmem := hnonzero (s12 * g) (hcol0 0 |>.trans hg00) (hcol0 1 |>.trans hg10)
        (hcol0 2 |>.trans hg20) (hrow0 1 |>.trans hg01) (hrow0 2 |>.trans hg02)
        hsum (hs12_col1.2.1 ▸ h21)
      exact (by simp : g = s12⁻¹ * (s12 * g)) ▸ H.mul_mem (H.inv_mem (slSwap_mem_closure _)) hmem
    · exact hnonzero g hg00 hg10 hg20 hg01 hg02 hn h11

/-- **Finite generation of `SL(Fin 3, ℤ)`**: the six elementary transvections `transvection hij 1`
(`i ≠ j`) generate `SL(Fin 3, ℤ)`. -/
theorem closure_sl3TransvectionGenerators :
    Subgroup.closure
      (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let H := Subgroup.closure
    (sl3TransvectionGenerators : Set (Matrix.SpecialLinearGroup (Fin 3) ℤ))
  obtain ⟨u, hu, h00, h10, h20⟩ := reduce_col0_int g
  let g₁ := u * g
  let r01 := transvection (by decide : (0 : Fin 3) ≠ 1) (-g₁ 0 1)
  let r02 := transvection (by decide : (0 : Fin 3) ≠ 2) (-g₁ 0 2)
  let g₂ := g₁ * r01 * r02
  have hg₂_mem : g₂ ∈ H := by
    refine reduce_bottom_right_int g₂ ?_ ?_ ?_ ?_ ?_
    · change ((g₁ * r01 * r02 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ) 0 0 = 1
      simp only [r01, r02, mul_transvection_entry]; dsimp only [g₁]; simp [h00]
    · change ((g₁ * r01 * r02 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ) 1 0 = 0
      simp only [r01, r02, mul_transvection_entry]; dsimp only [g₁]; simp [h10]
    · change ((g₁ * r01 * r02 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ) 2 0 = 0
      simp only [r01, r02, mul_transvection_entry]; dsimp only [g₁]; simp [h20]
    · change ((g₁ * r01 * r02 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 0
      simp only [r01, r02, mul_transvection_entry]; dsimp only [g₁]; simp [h00]
    · change ((g₁ * r01 * r02 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
        Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0
      simp only [r01, r02, mul_transvection_entry]; dsimp only [g₁]; simp [h00]
  have hr01 : r01 ∈ H := transvection_mem_closure_sl3TransvectionGenerators _ _
  have hr02 : r02 ∈ H := transvection_mem_closure_sl3TransvectionGenerators _ _
  have hg₁_mem : g₁ ∈ H := by
    have : g₁ = g₂ * r02⁻¹ * r01⁻¹ := by simp [g₂, mul_assoc]
    rw [this]
    exact H.mul_mem (H.mul_mem hg₂_mem (H.inv_mem hr02)) (H.inv_mem hr01)
  exact (by simp [g₁] : g = u⁻¹ * g₁) ▸ H.mul_mem (H.inv_mem hu) hg₁_mem

private theorem map_transvection_intCast (N : ℕ) {i j : Fin 3} (hij : i ≠ j) (b : ℤ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (transvection hij b) =
      transvection hij ((b : ZMod N)) := by
  ext a c
  simp [transvection_coe, Matrix.single, Matrix.one_apply]

private theorem transvection_mem_range_map_zmod (p : ℕ) [Fact p.Prime]
    {i j : Fin 3} (hij : i ≠ j) (c : ZMod p) :
    transvection hij c ∈
      (Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod p))).range := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨transvection hij (c.val : ℤ), ?_⟩
  simp [map_transvection_intCast]

private noncomputable def slDiag2 {R : Type*} [CommRing R] {i j : Fin 3} (hij : i ≠ j)
    (u : Rˣ) : Matrix.SpecialLinearGroup (Fin 3) R :=
  transvection hij (u : R) * transvection hij.symm (-((u⁻¹ : Rˣ) : R)) *
    transvection hij (u : R) *
    (transvection hij (-1) * transvection hij.symm 1 * transvection hij (-1))

private theorem slDiag2_mem_range_map (p : ℕ) [Fact p.Prime] {i j : Fin 3} (hij : i ≠ j)
    (u : (ZMod p)ˣ) :
    slDiag2 hij u ∈
      (Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod p))).range := by
  let R := (Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod p))).range
  exact R.mul_mem
    (R.mul_mem (R.mul_mem (transvection_mem_range_map_zmod p hij (u : ZMod p))
      (transvection_mem_range_map_zmod p hij.symm (-((u⁻¹ : (ZMod p)ˣ) : ZMod p))))
      (transvection_mem_range_map_zmod p hij (u : ZMod p)))
    (R.mul_mem (R.mul_mem (transvection_mem_range_map_zmod p hij (-1))
      (transvection_mem_range_map_zmod p hij.symm 1))
      (transvection_mem_range_map_zmod p hij (-1)))

private theorem transvection_entry {R : Type*} [CommRing R]
    {i j : Fin 3} (hij : i ≠ j) (c : R) (a b : Fin 3) :
    ((transvection hij c : Matrix.SpecialLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) a b =
      (if a = b then 1 else 0) + (if i = a ∧ j = b then c else 0) := by
  rw [transvection_coe]
  simp [Matrix.one_apply, Matrix.single]

private theorem slDiag2_zero_one_entries {R : Type*} [CommRing R] (u : Rˣ) :
    ∀ a b : Fin 3,
      ((slDiag2 (by decide : (0 : Fin 3) ≠ 1) u :
        Matrix.SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) a b =
        (Matrix.diagonal ![(u : R), (u⁻¹ : Rˣ), 1]) a b := by
  intro a b
  simp only [slDiag2, coe_mul, Matrix.mul_apply, Fin.sum_univ_three, transvection_entry]
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]

private theorem slDiag2_one_two_entries {R : Type*} [CommRing R] (u : Rˣ) :
    ∀ a b : Fin 3,
      ((slDiag2 (by decide : (1 : Fin 3) ≠ 2) u :
        Matrix.SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) a b =
        (Matrix.diagonal ![1, (u : R), (u⁻¹ : Rˣ)]) a b := by
  intro a b
  simp only [slDiag2, coe_mul, Matrix.mul_apply, Fin.sum_univ_three, transvection_entry]
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]

private theorem slDiag2_prod_eq_diagonal {R : Type*} [CommRing R] (u v : Rˣ) :
    ((slDiag2 (by decide : (0 : Fin 3) ≠ 1) u *
        slDiag2 (by decide : (1 : Fin 3) ≠ 2) (u * v) :
        Matrix.SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      Matrix.diagonal ![(u : R), (v : R), ((u * v)⁻¹ : Rˣ)] := by
  ext a b
  rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [slDiag2_zero_one_entries, slDiag2_one_two_entries]
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal, Units.val_mul]

private theorem zmod_exists_inv_of_ne_zero (p : ℕ) [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    ∃ u : (ZMod p)ˣ, (u : ZMod p) = x := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : x.val.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hx
      ((ZMod.natCast_zmod_val x).symm.trans ((ZMod.natCast_eq_zero_iff x.val p).mpr hdvd))).symm
  refine ⟨ZMod.unitOfCoprime x.val hcop, ?_⟩
  simp

/-- Entrywise reduction modulo a prime `p` is a surjective group homomorphism
`SL(Fin 3, ℤ) →* SL(Fin 3, ZMod p)`. -/
theorem map_intCast_zmod_three_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) :
        Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro g _
  let R := (Matrix.SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod p))).range
  have htr {i j : Fin 3} (hij : i ≠ j) (c : ZMod p) : transvection hij c ∈ R :=
    transvection_mem_range_map_zmod p hij c
  have hswap {i j : Fin 3} (hij : i ≠ j) : slSwap (R := ZMod p) hij ∈ R :=
    R.mul_mem (R.mul_mem (htr hij 1) (htr hij.symm (-1))) (htr hij 1)
  obtain ⟨u₀, hu₀, hg₁00⟩ : ∃ u₀ ∈ R, (u₀ * g) 0 0 ≠ 0 := by
    by_cases h00 : g 0 0 ≠ 0
    · exact ⟨1, R.one_mem, by simpa using h00⟩
    · push Not at h00
      by_cases h10 : g 1 0 ≠ 0
      · have hs := (slSwap01_mul_col0 g).1
        exact ⟨slSwap (R := ZMod p) (by decide : (0 : Fin 3) ≠ 1), hswap _, hs ▸ h10⟩
      · push Not at h10
        have h20 : g 2 0 ≠ 0 := fun h20 ↦ col0_not_all_zero g ⟨h00, h10, h20⟩
        have hs := (slSwap02_mul_col0 g).1
        exact ⟨slSwap (R := ZMod p) (by decide : (0 : Fin 3) ≠ 2), hswap _, hs ▸ h20⟩
  let g₁ := u₀ * g
  obtain ⟨ua₀, hua₀⟩ := zmod_exists_inv_of_ne_zero p hg₁00
  have hua₀_inv : ((ua₀⁻¹ : (ZMod p)ˣ) : ZMod p) * g₁ 0 0 = 1 := by
    rw [← hua₀, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let c₁₀ : ZMod p := -g₁ 1 0 * (ua₀⁻¹ : (ZMod p)ˣ)
  let c₂₀ : ZMod p := -g₁ 2 0 * (ua₀⁻¹ : (ZMod p)ˣ)
  let g₂ := transvection (by decide : (2 : Fin 3) ≠ 0) c₂₀ *
    (transvection (by decide : (1 : Fin 3) ≠ 0) c₁₀ * g₁)
  have hg₂_col0 : g₂ 0 0 = g₁ 0 0 ∧ g₂ 1 0 = 0 ∧ g₂ 2 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · change ((transvection (by decide : (2 : Fin 3) ≠ 0) c₂₀ *
        (transvection (by decide : (1 : Fin 3) ≠ 0) c₁₀ * g₁) :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 0 = _
      rw [transvection_mul_entry]; simp [transvection_mul_entry]
    · change ((transvection (by decide : (2 : Fin 3) ≠ 0) c₂₀ *
        (transvection (by decide : (1 : Fin 3) ≠ 0) c₁₀ * g₁) :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 0 = 0
      rw [transvection_mul_entry]; simp only [Fin.reduceEq, ↓reduceIte, transvection_mul_entry]
      dsimp [c₁₀]; linear_combination -g₁ 1 0 * hua₀_inv
    · change ((transvection (by decide : (2 : Fin 3) ≠ 0) c₂₀ *
        (transvection (by decide : (1 : Fin 3) ≠ 0) c₁₀ * g₁) :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 0 = 0
      rw [transvection_mul_entry]; simp only [↓reduceIte, transvection_mul_entry, Fin.reduceEq]
      dsimp [c₂₀]; linear_combination -g₁ 2 0 * hua₀_inv
  let r₀₁ : ZMod p := -g₂ 0 1 * (ua₀⁻¹ : (ZMod p)ˣ)
  let r₀₂ : ZMod p := -g₂ 0 2 * (ua₀⁻¹ : (ZMod p)ˣ)
  let g₃ := g₂ * transvection (by decide : (0 : Fin 3) ≠ 1) r₀₁ *
    transvection (by decide : (0 : Fin 3) ≠ 2) r₀₂
  have hg₃_border : g₃ 0 0 = g₁ 0 0 ∧ g₃ 1 0 = 0 ∧ g₃ 2 0 = 0 ∧ g₃ 0 1 = 0 ∧ g₃ 0 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ((g₂ * transvection (by decide : (0 : Fin 3) ≠ 1) r₀₁ *
        transvection (by decide : (0 : Fin 3) ≠ 2) r₀₂ :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 0 = _
      rw [mul_transvection_entry]; simp [mul_transvection_entry, hg₂_col0.1]
    · change ((g₂ * transvection (by decide : (0 : Fin 3) ≠ 1) r₀₁ *
        transvection (by decide : (0 : Fin 3) ≠ 2) r₀₂ :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 0 = 0
      rw [mul_transvection_entry]; simp [mul_transvection_entry, hg₂_col0.2.1]
    · change ((g₂ * transvection (by decide : (0 : Fin 3) ≠ 1) r₀₁ *
        transvection (by decide : (0 : Fin 3) ≠ 2) r₀₂ :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 0 = 0
      rw [mul_transvection_entry]; simp [mul_transvection_entry, hg₂_col0.2.2]
    · change ((g₂ * transvection (by decide : (0 : Fin 3) ≠ 1) r₀₁ *
        transvection (by decide : (0 : Fin 3) ≠ 2) r₀₂ :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 1 = 0
      rw [mul_transvection_entry]
      simp only [Fin.reduceEq, ↓reduceIte, mul_transvection_entry, hg₂_col0.1]
      dsimp [r₀₁]; linear_combination -g₂ 0 1 * hua₀_inv
    · change ((g₂ * transvection (by decide : (0 : Fin 3) ≠ 1) r₀₁ *
        transvection (by decide : (0 : Fin 3) ≠ 2) r₀₂ :
        Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 2 = 0
      rw [mul_transvection_entry]
      simp only [↓reduceIte, mul_transvection_entry, Fin.reduceEq, hg₂_col0.1]
      dsimp [r₀₂]; linear_combination -g₂ 0 2 * hua₀_inv
  obtain ⟨u₁, hu₁, hg₄_spec⟩ :
      ∃ u₁ ∈ R,
        (u₁ * g₃) 0 0 = g₁ 0 0 ∧ (u₁ * g₃) 1 0 = 0 ∧ (u₁ * g₃) 2 0 = 0 ∧
        (u₁ * g₃) 0 1 = 0 ∧ (u₁ * g₃) 0 2 = 0 ∧ (u₁ * g₃) 1 1 ≠ 0 := by
    by_cases h11 : g₃ 1 1 ≠ 0
    · exact ⟨1, R.one_mem,
        by simpa using hg₃_border.1, by simpa using hg₃_border.2.1,
        by simpa using hg₃_border.2.2.1, by simpa using hg₃_border.2.2.2.1,
        by simpa using hg₃_border.2.2.2.2, by simpa using h11⟩
    · push Not at h11
      have h21 : g₃ 2 1 ≠ 0 := by
        intro h21
        have hdet : (g₃ : Matrix (Fin 3) (Fin 3) (ZMod p)).det = 1 := g₃.2
        rw [det_fin_three_eq] at hdet
        change g₃ 0 0 * (g₃ 1 1 * g₃ 2 2 - g₃ 1 2 * g₃ 2 1) - g₃ 1 0 * _ + g₃ 2 0 * _ = 1
          at hdet
        rw [hg₃_border.2.1, hg₃_border.2.2.1, h11, h21] at hdet
        simp at hdet
      let s12 := slSwap (R := ZMod p) (by decide : (1 : Fin 3) ≠ 2)
      have hs12_row0 : ∀ b, (s12 * g₃) 0 b = g₃ 0 b := fun b ↦ by
        simp only [s12, slSwap, mul_assoc, transvection_mul_entry]; simp
      have hs12_col0 : ∀ a, (s12 * g₃) a 0 = g₃ a 0 := fun a ↦ by
        simp only [s12, slSwap, mul_assoc, transvection_mul_entry]
        fin_cases a <;> simp [hg₃_border.1, hg₃_border.2.1, hg₃_border.2.2.1]
      refine ⟨s12, hswap _,
        (hs12_col0 0).trans hg₃_border.1,
        (hs12_col0 1).trans hg₃_border.2.1,
        (hs12_col0 2).trans hg₃_border.2.2.1,
        (hs12_row0 1).trans hg₃_border.2.2.2.1,
        (hs12_row0 2).trans hg₃_border.2.2.2.2,
        (slSwap12_mul_col1 g₃).2.1 ▸ h21⟩
  let g₄ := u₁ * g₃
  have hg₄00 : g₄ 0 0 = g₁ 0 0 := hg₄_spec.1
  have hg₄10 : g₄ 1 0 = 0 := hg₄_spec.2.1
  have hg₄20 : g₄ 2 0 = 0 := hg₄_spec.2.2.1
  have hg₄01 : g₄ 0 1 = 0 := hg₄_spec.2.2.2.1
  have hg₄02 : g₄ 0 2 = 0 := hg₄_spec.2.2.2.2.1
  have hg₄11 : g₄ 1 1 ≠ 0 := hg₄_spec.2.2.2.2.2
  obtain ⟨ub₁, hub₁⟩ := zmod_exists_inv_of_ne_zero p hg₄11
  have hub₁_inv : ((ub₁⁻¹ : (ZMod p)ˣ) : ZMod p) * g₄ 1 1 = 1 := by
    rw [← hub₁, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let c₂₁ : ZMod p := -g₄ 2 1 * (ub₁⁻¹ : (ZMod p)ˣ)
  let r₁₂ : ZMod p := -g₄ 1 2 * (ub₁⁻¹ : (ZMod p)ˣ)
  let g₅ := transvection (by decide : (2 : Fin 3) ≠ 1) c₂₁ * g₄ *
    transvection (by decide : (1 : Fin 3) ≠ 2) r₁₂
  have hg₅_diag : ∀ i j : Fin 3, i ≠ j → g₅ i j = 0 := by
    intro i j hij
    change ((transvection (by decide : (2 : Fin 3) ≠ 1) c₂₁ * g₄ *
      transvection (by decide : (1 : Fin 3) ≠ 2) r₁₂ :
      Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) i j = 0
    rw [mul_transvection_entry]
    simp only [transvection_mul_entry]
    fin_cases i <;> fin_cases j <;> simp at hij
    · simp [hg₄01]
    · simp [hg₄02, hg₄01]
    · simp [hg₄10]
    · norm_num; dsimp [r₁₂]; linear_combination -g₄ 1 2 * hub₁_inv
    · simp [hg₄20, hg₄10]
    · norm_num; dsimp [c₂₁]; linear_combination -g₄ 2 1 * hub₁_inv
  have hg₅00 : g₅ 0 0 = g₁ 0 0 := by
    change ((transvection (by decide : (2 : Fin 3) ≠ 1) c₂₁ * g₄ *
      transvection (by decide : (1 : Fin 3) ≠ 2) r₁₂ :
      Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 0 = _
    rw [mul_transvection_entry]; simp [transvection_mul_entry, hg₄00]
  have hg₅11 : g₅ 1 1 = g₄ 1 1 := by
    change ((transvection (by decide : (2 : Fin 3) ≠ 1) c₂₁ * g₄ *
      transvection (by decide : (1 : Fin 3) ≠ 2) r₁₂ :
      Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 1 = _
    rw [mul_transvection_entry]; simp [transvection_mul_entry]
  have hg₅22 : g₅ 2 2 = ((ua₀ * ub₁)⁻¹ : (ZMod p)ˣ) := by
    have hdet : (g₅ : Matrix (Fin 3) (Fin 3) (ZMod p)).det = 1 := g₅.2
    rw [det_fin_three_eq] at hdet
    change g₅ 0 0 * (g₅ 1 1 * g₅ 2 2 - g₅ 1 2 * g₅ 2 1) -
      g₅ 1 0 * (g₅ 0 1 * g₅ 2 2 - g₅ 0 2 * g₅ 2 1) +
      g₅ 2 0 * (g₅ 0 1 * g₅ 1 2 - g₅ 0 2 * g₅ 1 1) = 1 at hdet
    rw [hg₅_diag 1 2 (by decide), hg₅_diag 2 1 (by decide), hg₅_diag 1 0 (by decide),
      hg₅_diag 2 0 (by decide), hg₅00, hg₅11, ← hua₀, ← hub₁] at hdet
    simp only [mul_zero, sub_zero, zero_mul, add_zero] at hdet
    calc g₅ 2 2 = (((ua₀ * ub₁)⁻¹ * (ua₀ * ub₁) : (ZMod p)ˣ) : ZMod p) * g₅ 2 2 := by simp
      _ = ((ua₀ * ub₁)⁻¹ : (ZMod p)ˣ) * ((ua₀ : ZMod p) * ((ub₁ : ZMod p) * g₅ 2 2)) := by
          push_cast; ring
      _ = ((ua₀ * ub₁)⁻¹ : (ZMod p)ˣ) := by rw [hdet, mul_one]
  have hg₅_eq : g₅ =
      slDiag2 (by decide : (0 : Fin 3) ≠ 1) ua₀ *
        slDiag2 (by decide : (1 : Fin 3) ≠ 2) (ua₀ * ub₁) := by
    ext i j
    rw [slDiag2_prod_eq_diagonal]
    fin_cases i <;> fin_cases j <;> dsimp only
    · rw [Matrix.diagonal_apply_eq]; exact hg₅00.trans hua₀.symm
    · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hg₅_diag 0 1 (by decide)
    · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hg₅_diag 0 2 (by decide)
    · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hg₅_diag 1 0 (by decide)
    · rw [Matrix.diagonal_apply_eq]; exact hg₅11.trans hub₁.symm
    · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hg₅_diag 1 2 (by decide)
    · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hg₅_diag 2 0 (by decide)
    · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact hg₅_diag 2 1 (by decide)
    · rw [Matrix.diagonal_apply_eq]; exact hg₅22
  have hg₅_mem : g₅ ∈ R := by
    rw [hg₅_eq]
    exact R.mul_mem (slDiag2_mem_range_map p _ _) (slDiag2_mem_range_map p _ _)
  have hg₄_mem : g₄ ∈ R := by
    let tL := transvection (by decide : (2 : Fin 3) ≠ 1) c₂₁
    let tR := transvection (by decide : (1 : Fin 3) ≠ 2) r₁₂
    have : g₄ = tL⁻¹ * g₅ * tR⁻¹ := by dsimp [g₅, tL, tR]; group
    rw [this]
    exact R.mul_mem (R.mul_mem (R.inv_mem (htr _ _)) hg₅_mem) (R.inv_mem (htr _ _))
  have hg₃_mem : g₃ ∈ R :=
    (by simp [g₄] : g₃ = u₁⁻¹ * g₄) ▸ R.mul_mem (R.inv_mem hu₁) hg₄_mem
  have hg₂_mem : g₂ ∈ R := by
    let r1 := transvection (by decide : (0 : Fin 3) ≠ 1) r₀₁
    let r2 := transvection (by decide : (0 : Fin 3) ≠ 2) r₀₂
    have : g₂ = g₃ * r2⁻¹ * r1⁻¹ := by dsimp [g₃, r1, r2]; group
    rw [this]
    exact R.mul_mem (R.mul_mem hg₃_mem (R.inv_mem (htr _ _))) (R.inv_mem (htr _ _))
  have hg₁_mem : g₁ ∈ R := by
    let l1 := transvection (by decide : (1 : Fin 3) ≠ 0) c₁₀
    let l2 := transvection (by decide : (2 : Fin 3) ≠ 0) c₂₀
    have : g₁ = l1⁻¹ * (l2⁻¹ * g₂) := by dsimp [g₂, l1, l2]; group
    rw [this]
    exact R.mul_mem (R.inv_mem (htr _ _)) (R.mul_mem (R.inv_mem (htr _ _)) hg₂_mem)
  exact (by simp [g₁] : g = u₀⁻¹ * g₁) ▸ R.mul_mem (R.inv_mem hu₀) hg₁_mem

/-! ### 5. `2`-transitivity on `ℙ²(ZMod p)` and the diagonal `ℓ²` representation -/

/-- **Two-transitivity of `SL(Fin 3, ℤ)` on `ℙ²(ZMod p)`:** for any two pairs of distinct points
`x₁ ≠ x₂` and `y₁ ≠ y₂` in `projPlaneZMod p`, there exists `g ∈ SL(Fin 3, ℤ)` sending `x₁ ↦ y₁`
and `x₂ ↦ y₂`. -/
theorem projPlanePerm_twoTransitive (p : ℕ) [Fact p.Prime]
    {x₁ x₂ y₁ y₂ : projPlaneZMod p} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      projPlanePerm p g x₁ = y₁ ∧ projPlanePerm p g x₂ = y₂ := by
  have h2 :
      MulAction.IsMultiplyPretransitive
        (Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
        (Projectivization (ZMod p) (Fin 3 → ZMod p)) 2 :=
    inferInstance
  obtain ⟨g', hg'₁, hg'₂⟩ := MulAction.is_two_pretransitive_iff.mp h2 hx hy
  obtain ⟨g, rfl⟩ := map_intCast_zmod_three_surjective p g'
  exact ⟨g, hg'₁, hg'₂⟩

/-- The diagonal permutation homomorphism of `SL(Fin 3, ℤ)` on
`projPlaneZMod p × projPlaneZMod p`. -/
noncomputable def projPlaneDiagPerm (p : ℕ) [Fact p.Prime] :
    Matrix.SpecialLinearGroup (Fin 3) ℤ →*
      Equiv.Perm (projPlaneZMod p × projPlaneZMod p) where
  toFun g := Equiv.prodCongr (projPlanePerm p g) (projPlanePerm p g)
  map_one' := by ext z <;> simp
  map_mul' g h := by ext z <;> simp

/-- Evaluation of `projPlaneDiagPerm p g` on a pair `(x, y)`. -/
@[simp]
theorem projPlaneDiagPerm_apply (p : ℕ) [Fact p.Prime]
    (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) (z : projPlaneZMod p × projPlaneZMod p) :
    projPlaneDiagPerm p g z = (projPlanePerm p g z.1, projPlanePerm p g z.2) := by
  dsimp only [projPlaneDiagPerm]
  rfl

/-- The diagonal unitary representation of `SL(Fin 3, ℤ)` on
`ℓ²(projPlaneZMod p × projPlaneZMod p, ℂ)`. -/
noncomputable def projPlaneDiagRep (p : ℕ) [Fact p.Prime] :
    ContRepresentation ℂ (Matrix.SpecialLinearGroup (Fin 3) ℤ)
      (lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2) :=
  lpPermRep (projPlaneDiagPerm p)

/-- Coordinate evaluation of `projPlaneDiagRep p g ξ`. -/
@[simp]
theorem projPlaneDiagRep_apply (p : ℕ) [Fact p.Prime]
    (g : Matrix.SpecialLinearGroup (Fin 3) ℤ)
    (ξ : lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2)
    (z : projPlaneZMod p × projPlaneZMod p) :
    projPlaneDiagRep p g ξ z = ξ ((projPlanePerm p g)⁻¹ z.1, (projPlanePerm p g)⁻¹ z.2) := by
  dsimp only [projPlaneDiagRep, lpPermRep]
  rfl

/-- The diagonal representation `projPlaneDiagRep p` is unitary. -/
theorem isUnitary_projPlaneDiagRep (p : ℕ) [Fact p.Prime] :
    (projPlaneDiagRep p).IsUnitary :=
  lpPermRep_isUnitary (projPlaneDiagPerm p)

/-- `projPlaneDiagRep p` factors through the congruence subgroup family
`congruenceFamily (Fin 3)`. -/
theorem factorsThroughFamily_projPlaneDiagRep (p : ℕ) [Fact p.Prime] :
    (projPlaneDiagRep p).FactorsThroughFamily (congruenceFamily (Fin 3)) := by
  refine lpPermRep_factorsThrough_congruenceFamily p (projPlaneDiagPerm p) fun g hg ↦ ?_
  rw [MonoidHom.mem_ker]
  ext z <;>
    simp [MonoidHom.mem_ker.mp (principalCongruenceSubgroupZMod_le_ker_projPlanePerm p hg)]

/-- The diagonal indicator vector in `ℓ²(projPlaneZMod p × projPlaneZMod p, ℂ)`, taking the value
`1` on `(x, x)` and `0` on `(x, y)` for `x ≠ y`. -/
noncomputable def diagVec (p : ℕ) [Fact p.Prime] :
    lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2 :=
  ⟨fun z ↦ if z.1 = z.2 then 1 else 0, Memℓp.all _⟩

/-- Coordinate evaluation of `diagVec p`. -/
@[simp]
theorem diagVec_apply (p : ℕ) [Fact p.Prime] (z : projPlaneZMod p × projPlaneZMod p) :
    diagVec p z = if z.1 = z.2 then 1 else 0 := by
  dsimp only [diagVec]

/-- The all-ones vector in `ℓ²(projPlaneZMod p × projPlaneZMod p, ℂ)`, taking the value `1`
everywhere. -/
noncomputable def allOnesMatVec (p : ℕ) [Fact p.Prime] :
    lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2 :=
  ⟨fun _ ↦ 1, Memℓp.all _⟩

/-- Coordinate evaluation of `allOnesMatVec p`. -/
@[simp]
theorem allOnesMatVec_apply (p : ℕ) [Fact p.Prime] (z : projPlaneZMod p × projPlaneZMod p) :
    allOnesMatVec p z = 1 := by
  dsimp only [allOnesMatVec]

/-- `diagVec p` is invariant under `projPlaneDiagRep p`. -/
theorem diagVec_mem_invariants (p : ℕ) [Fact p.Prime] :
    diagVec p ∈ (projPlaneDiagRep p).invariants := by
  intro g
  ext z
  simp

/-- `allOnesMatVec p` is invariant under `projPlaneDiagRep p`. -/
theorem allOnesMatVec_mem_invariants (p : ℕ) [Fact p.Prime] :
    allOnesMatVec p ∈ (projPlaneDiagRep p).invariants := by
  intro g
  ext z
  simp

/-- `diagVec p` and `allOnesMatVec p` are linearly independent over `ℂ`. -/
theorem linearIndependent_diagVec_allOnesMatVec (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℂ ![diagVec p, allOnesMatVec p] := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_ne_projPlaneZMod p
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrArg
    (fun ξ : lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2 ↦ ξ (x₀, y₀)) hc
  have h2 := congrArg
    (fun ξ : lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2 ↦ ξ (x₀, x₀)) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagVec_apply,
    allOnesMatVec_apply, hxy₀, ↓reduceIte, mul_zero, mul_one, zero_add,
    lp.coeFn_zero, Pi.zero_apply] at h1 h2
  intro i
  fin_cases i
  · have hc0 : c 0 = 0 := by linear_combination h2 - h1
    simpa using hc0
  · simpa using h1

/-- **Two-dimensional invariant subspace of `projPlaneDiagRep p`:** the `SL(Fin 3, ℤ)`-invariant
vectors in `ℓ²(ℙ²(ZMod p) × ℙ²(ZMod p), ℂ)` are precisely the `ℂ`-linear combinations of
`diagVec p` and `allOnesMatVec p`. -/
theorem invariants_projPlaneDiagRep (p : ℕ) [Fact p.Prime] :
    (projPlaneDiagRep p).invariants = Submodule.span ℂ {diagVec p, allOnesMatVec p} := by
  apply le_antisymm
  · intro ξ hξ
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_ne_projPlaneZMod p
    let a : ℂ := ξ (x₀, x₀) - ξ (x₀, y₀)
    let b : ℂ := ξ (x₀, y₀)
    have hξ_eq : ξ = a • diagVec p + b • allOnesMatVec p := by
      ext z
      rcases z with ⟨x, y⟩
      by_cases hxy : x = y
      · subst hxy
        have htrans : ∃ g : Matrix.SpecialLinearGroup (Fin 3) ℤ, projPlanePerm p g x = x₀ := by
          by_cases hx_eq : x = x₀
          · exact ⟨1, by simp [hx_eq]⟩
          · obtain ⟨g, hg, _⟩ := projPlanePerm_twoTransitive p (hx := hx_eq) (hy := hxy₀)
            exact ⟨g, hg⟩
        obtain ⟨g, hg⟩ := htrans
        have hinv := congrArg
          (fun η : lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2 ↦ η (x₀, x₀)) (hξ g)
        have hginv : (projPlanePerm p g)⁻¹ x₀ = x := by
          rw [← hg]
          exact Equiv.symm_apply_apply (projPlanePerm p g) x
        simp only [projPlaneDiagRep_apply, hginv] at hinv
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          diagVec_apply, ↓reduceIte, mul_one, allOnesMatVec_apply, a, b, hinv, sub_add_cancel]
      · obtain ⟨g, hg₁, hg₂⟩ := projPlanePerm_twoTransitive p hxy hxy₀
        have hinv := congrArg
          (fun η : lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2 ↦ η (x₀, y₀)) (hξ g)
        have hg₁' : (projPlanePerm p g)⁻¹ x₀ = x := by
          rw [← hg₁]
          exact Equiv.symm_apply_apply (projPlanePerm p g) x
        have hg₂' : (projPlanePerm p g)⁻¹ y₀ = y := by
          rw [← hg₂]
          exact Equiv.symm_apply_apply (projPlanePerm p g) y
        simp only [projPlaneDiagRep_apply, hg₁', hg₂'] at hinv
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          diagVec_apply, hxy, ↓reduceIte, mul_zero, zero_add, allOnesMatVec_apply, mul_one,
          a, b, hinv]
    rw [hξ_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact diagVec_mem_invariants p
    · exact allOnesMatVec_mem_invariants p

/-- The invariant subspace `(projPlaneDiagRep p).invariants` has complex dimension `2`. -/
theorem finrank_invariants_projPlaneDiagRep (p : ℕ) [Fact p.Prime] :
    Module.finrank ℂ (projPlaneDiagRep p).invariants = 2 := by
  rw [invariants_projPlaneDiagRep]
  have hrange : ({diagVec p, allOnesMatVec p} :
      Set (lp (fun _ : projPlaneZMod p × projPlaneZMod p ↦ ℂ) 2)) =
      Set.range ![diagVec p, allOnesMatVec p] := by
    ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hrange, finrank_span_eq_card (linearIndependent_diagVec_allOnesMatVec p), Fintype.card_fin]

end Matrix.SpecialLinearGroup
