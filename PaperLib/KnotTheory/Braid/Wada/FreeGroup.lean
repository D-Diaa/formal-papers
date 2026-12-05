module

public import PaperLib.KnotTheory.Burau.FoxDerivation

/-!
# Wada's Free-Group Representation and Alternating-Cyclic Fox Jacobian

Masaaki Wada's free-group representation
`PaperLib.BraidGroup.wadaRep : BraidGroup n →* MulAut (FreeGroup (Fin n))` of the Artin braid group,
its alternating cyclic specialization `PaperLib.KnotTheory.altCyclicGroupHom` and
`PaperLib.KnotTheory.altCyclicRingHom`, and the contravariant Wada–Fox Jacobian
`PaperLib.KnotTheory.wadaFoxJacobian` over any associative unital ring `R`.

In 0-based `Fin n` and `Fin (n - 1)`, `BraidGroup.sigma i` sends `strand i ↦ x_i^2 * x_{i+1}`,
`strandSucc i ↦ x_{i+1}⁻¹ * x_i⁻¹ * x_{i+1}`, and fixes all remaining basis generators. Unlike
Artin's representation, Wada's representation preserves the alternating cyclic specialization
`x_k ↦ t ^ ((-1)^k)` (`altCyclicParam t k`), yielding
`wadaFoxJacobian n t (b₁ * b₂) = wadaFoxJacobian n t b₂ * wadaFoxJacobian n t b₁`.

## Main declarations

- `PaperLib.BraidGroup.wadaGen`, `PaperLib.BraidGroup.wadaInvGen`, `PaperLib.BraidGroup.wadaAut`,
  `PaperLib.BraidGroup.wadaAut_comm`, `PaperLib.BraidGroup.wadaAut_braid`,
  `PaperLib.BraidGroup.wadaRep`: elementary Wada generator maps, automorphisms of
  `FreeGroup (Fin n)`, distant commutation and braid relations, and `wadaRep n`.
- `PaperLib.BraidGroup.wadaRep_two_sigma_zero_ne_one`,
  `PaperLib.BraidGroup.wadaRep_three_not_commute`,
  `PaperLib.BraidGroup.wadaRep_castSuccHom_map_castSucc`,
  `PaperLib.BraidGroup.wadaRep_castSuccHom_of_last`: nontriviality, non-commutativity, and
  strand-inclusion equivariance for `wadaRep`.
- `PaperLib.KnotTheory.altCyclicParam`, `PaperLib.KnotTheory.altCyclicGroupHom`,
  `PaperLib.KnotTheory.altCyclicRingHom`, `PaperLib.KnotTheory.altCyclicGroupHom_wadaRep`,
  `PaperLib.KnotTheory.altCyclicRingHom_mapDomain_wadaRep`: alternating cyclic specialization and
  invariance under `wadaRep`.
- `PaperLib.KnotTheory.wadaFoxJacobian`, `PaperLib.KnotTheory.wadaFoxJacobian_one`,
  `PaperLib.KnotTheory.wadaFoxJacobian_mul`, `PaperLib.KnotTheory.endFoxJacobian_wadaAut_apply`,
  `PaperLib.KnotTheory.wadaFoxJacobian_sigma_apply`,
  `PaperLib.KnotTheory.wadaFoxJacobian_inv_sigma_apply`,
  `PaperLib.KnotTheory.map_wadaFoxJacobian`,
  `PaperLib.KnotTheory.wadaFoxJacobian_two_sigma_zero_ne_one`: the Wada–Fox Jacobian,
  contravariant multiplicativity, explicit crossing matrices, scalar base change, and nontriviality.
-/

public section

namespace PaperLib.BraidGroup

open TauCeti TauCeti.BraidGroup

/-! ### 1. Wada Elementary Automorphisms and Free-Group Braid Representation -/

section WadaRep

/-- Action of `sigma i` under Wada's representation on the basis of `FreeGroup (Fin n)`:
`strand i ↦ x_i^2 * x_{i+1}`, `strandSucc i ↦ x_{i+1}⁻¹ * x_i⁻¹ * x_{i+1}`, fixing other
generators. -/
def wadaGen {n : ℕ} (i : Fin (n - 1)) (k : Fin n) : FreeGroup (Fin n) :=
  if k = strand i then FreeGroup.of (strand i) ^ 2 * FreeGroup.of (strandSucc i)
  else if k = strandSucc i then
    (FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹ * FreeGroup.of (strandSucc i)
  else FreeGroup.of k

/-- Definitional piecewise formula for `PaperLib.BraidGroup.wadaGen i k`. -/
lemma wadaGen_def {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    wadaGen i k =
      if k = strand i then FreeGroup.of (strand i) ^ 2 * FreeGroup.of (strandSucc i)
      else if k = strandSucc i then
        (FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹ *
          FreeGroup.of (strandSucc i)
      else FreeGroup.of k := (rfl)

/-- Value of `PaperLib.BraidGroup.wadaGen i` at `strand i`. -/
@[simp, grind =] lemma wadaGen_strand {n : ℕ} (i : Fin (n - 1)) :
    wadaGen i (strand i) = FreeGroup.of (strand i) ^ 2 * FreeGroup.of (strandSucc i) := by
  simp only [wadaGen_def, ↓reduceIte]

/-- Value of `PaperLib.BraidGroup.wadaGen i` at `strandSucc i`. -/
@[simp, grind =] lemma wadaGen_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    wadaGen i (strandSucc i) =
      (FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹ *
        FreeGroup.of (strandSucc i) := by
  simp only [wadaGen_def, (strand_ne_strandSucc i).symm, ↓reduceIte]

/-- `PaperLib.BraidGroup.wadaGen i` fixes every basis index `k` distinct from `strand i` and
`strandSucc i`. -/
@[simp, grind =] lemma wadaGen_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) : wadaGen i k = FreeGroup.of k := by
  simp only [wadaGen_def, hk₁, hk₂, ↓reduceIte]

/-- Action of `(sigma i)⁻¹` under Wada's representation on the basis of `FreeGroup (Fin n)`:
`strand i ↦ x_i * x_{i+1}⁻¹ * x_i⁻¹`, `strandSucc i ↦ x_i * x_{i+1}^2`, fixing other
generators. -/
def wadaInvGen {n : ℕ} (i : Fin (n - 1)) (k : Fin n) : FreeGroup (Fin n) :=
  if k = strand i then
    FreeGroup.of (strand i) * (FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹
  else if k = strandSucc i then FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) ^ 2
  else FreeGroup.of k

/-- Definitional piecewise formula for `PaperLib.BraidGroup.wadaInvGen i k`. -/
lemma wadaInvGen_def {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    wadaInvGen i k =
      if k = strand i then
        FreeGroup.of (strand i) * (FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹
      else if k = strandSucc i then FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) ^ 2
      else FreeGroup.of k := (rfl)

/-- Value of `PaperLib.BraidGroup.wadaInvGen i` at `strand i`. -/
@[simp, grind =] lemma wadaInvGen_strand {n : ℕ} (i : Fin (n - 1)) :
    wadaInvGen i (strand i) =
      FreeGroup.of (strand i) * (FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹ := by
  simp only [wadaInvGen_def, ↓reduceIte]

/-- Value of `PaperLib.BraidGroup.wadaInvGen i` at `strandSucc i`. -/
@[simp, grind =] lemma wadaInvGen_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    wadaInvGen i (strandSucc i) = FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) ^ 2 := by
  simp only [wadaInvGen_def, (strand_ne_strandSucc i).symm, ↓reduceIte]

/-- `PaperLib.BraidGroup.wadaInvGen i` fixes every basis index `k` distinct from `strand i` and
`strandSucc i`. -/
@[simp, grind =] lemma wadaInvGen_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) : wadaInvGen i k = FreeGroup.of k := by
  simp only [wadaInvGen_def, hk₁, hk₂, ↓reduceIte]

private lemma lift_wadaInvGen_comp_lift_wadaGen {n : ℕ} (i : Fin (n - 1)) :
    (FreeGroup.lift (wadaInvGen i)).comp (FreeGroup.lift (wadaGen i)) = MonoidHom.id _ := by
  ext k; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
  by_cases hk₁ : k = strand i
  · subst hk₁; simp only [wadaGen_strand, sq, map_mul, FreeGroup.lift_apply_of, wadaInvGen_strand,
      wadaInvGen_strandSucc]; group
  · by_cases hk₂ : k = strandSucc i
    · subst hk₂; simp only [wadaGen_strandSucc, sq, map_mul, map_inv, FreeGroup.lift_apply_of,
        wadaInvGen_strand, wadaInvGen_strandSucc]; group
    · simp only [wadaGen_of_ne i hk₁ hk₂, FreeGroup.lift_apply_of, wadaInvGen_of_ne i hk₁ hk₂]

private lemma lift_wadaGen_comp_lift_wadaInvGen {n : ℕ} (i : Fin (n - 1)) :
    (FreeGroup.lift (wadaGen i)).comp (FreeGroup.lift (wadaInvGen i)) = MonoidHom.id _ := by
  ext k; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
  by_cases hk₁ : k = strand i
  · subst hk₁; simp only [wadaInvGen_strand, sq, map_mul, map_inv, FreeGroup.lift_apply_of,
      wadaGen_strand, wadaGen_strandSucc]; group
  · by_cases hk₂ : k = strandSucc i
    · subst hk₂; simp only [wadaInvGen_strandSucc, sq, map_mul, FreeGroup.lift_apply_of,
        wadaGen_strand, wadaGen_strandSucc]; group
    · simp only [wadaInvGen_of_ne i hk₁ hk₂, FreeGroup.lift_apply_of, wadaGen_of_ne i hk₁ hk₂]

/-- The elementary Wada automorphism of `FreeGroup (Fin n)` at crossing `i : Fin (n - 1)`. -/
def wadaAut {n : ℕ} (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  MonoidHom.toMulEquiv (FreeGroup.lift (wadaGen i)) (FreeGroup.lift (wadaInvGen i))
    (lift_wadaInvGen_comp_lift_wadaGen i) (lift_wadaGen_comp_lift_wadaInvGen i)

/-- Definitional formula for `PaperLib.BraidGroup.wadaAut i` via `FreeGroup.lift (wadaGen i)`. -/
lemma wadaAut_def {n : ℕ} (i : Fin (n - 1)) (w : FreeGroup (Fin n)) :
    wadaAut i w = FreeGroup.lift (wadaGen i) w := (rfl)

/-- Definitional formula for `(PaperLib.BraidGroup.wadaAut i).symm` via
`FreeGroup.lift (wadaInvGen i)`. -/
lemma wadaAut_symm_def {n : ℕ} (i : Fin (n - 1)) (w : FreeGroup (Fin n)) :
    (wadaAut i).symm w = FreeGroup.lift (wadaInvGen i) w := (rfl)

/-- Evaluating `PaperLib.BraidGroup.wadaAut i` on a free generator `FreeGroup.of k` gives
`PaperLib.BraidGroup.wadaGen i k`. -/
@[simp, grind =] lemma wadaAut_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    wadaAut i (FreeGroup.of k) = wadaGen i k := by rw [wadaAut_def, FreeGroup.lift_apply_of]

/-- Evaluating `(PaperLib.BraidGroup.wadaAut i).symm` on a free generator `FreeGroup.of k` gives
`PaperLib.BraidGroup.wadaInvGen i k`. -/
@[simp, grind =] lemma wadaAut_symm_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    (wadaAut i).symm (FreeGroup.of k) = wadaInvGen i k := by
  rw [wadaAut_symm_def, FreeGroup.lift_apply_of]

private lemma wadaAut_comm_of_add_two_le {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 2 ≤ j) :
    wadaAut i * wadaAut j = wadaAut j * wadaAut i := by
  apply MulEquiv.toMonoidHom_injective; ext k
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  have hij1 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hij2 : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have hij3 : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hij4 : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  by_cases hk1 : k = strand i
  · subst hk1; simp only [wadaAut_of, wadaGen_strand, map_mul, map_pow,
      wadaGen_of_ne j hij1 hij2, wadaGen_of_ne j hij3 hij4]
  · by_cases hk2 : k = strandSucc i
    · subst hk2; simp only [wadaAut_of, wadaGen_of_ne j hij3 hij4, wadaGen_strandSucc, map_mul,
        map_inv, wadaAut_of, wadaGen_of_ne j hij1 hij2]
    · by_cases hk3 : k = strand j
      · subst hk3; simp only [wadaAut_of, wadaGen_strand, map_mul, map_pow,
          wadaGen_of_ne i hij1.symm hij3.symm, wadaGen_of_ne i hij2.symm hij4.symm]
      · by_cases hk4 : k = strandSucc j
        · subst hk4; simp only [wadaAut_of, wadaGen_strandSucc, map_mul, map_inv,
            wadaGen_of_ne i hij2.symm hij4.symm, wadaGen_of_ne i hij1.symm hij3.symm]
        · simp only [wadaAut_of, wadaGen_of_ne j hk3 hk4, wadaGen_of_ne i hk1 hk2]

/-- Distant elementary Wada automorphisms commute in `MulAut (FreeGroup (Fin n))`. -/
theorem wadaAut_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    wadaAut i * wadaAut j = wadaAut j * wadaAut i := by
  rcases h with hij | hji
  · exact wadaAut_comm_of_add_two_le hij
  · exact (wadaAut_comm_of_add_two_le hji).symm

private lemma wadaAut_braid_of_succ {n : ℕ} {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    wadaAut i * wadaAut j * wadaAut i = wadaAut j * wadaAut i * wadaAut j := by
  apply MulEquiv.toMonoidHom_injective; ext k
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  have hs : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hij1 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hij2 : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have hij4 : strandSucc j ≠ strand i := hij2.symm
  have hij5 : strandSucc j ≠ strandSucc i :=
    (strandSucc_ne_strandSucc (Fin.ne_of_val_ne (by omega))).symm
  have hjs : wadaGen j (strandSucc i) =
      FreeGroup.of (strandSucc i) ^ 2 * FreeGroup.of (strandSucc j) := by rw [← hs, wadaGen_strand]
  have his : wadaGen i (strand j) = (FreeGroup.of (strandSucc i))⁻¹ *
      (FreeGroup.of (strand i))⁻¹ * FreeGroup.of (strandSucc i) := by rw [hs, wadaGen_strandSucc]
  by_cases hk1 : k = strand i
  · subst hk1; simp only [wadaAut_of, wadaGen_strand, wadaGen_strandSucc, wadaGen_of_ne j hij1 hij2,
      wadaGen_of_ne i hij4 hij5, hjs, sq, map_mul]; group
  · by_cases hk2 : k = strandSucc i
    · subst hk2; simp only [wadaAut_of, wadaGen_strand, wadaGen_strandSucc,
        wadaGen_of_ne j hij1 hij2, wadaGen_of_ne i hij4 hij5, hjs, sq, map_mul, map_inv]
      rw [hs]; group
    · by_cases hk3 : k = strandSucc j
      · subst hk3; simp only [wadaAut_of, wadaGen_strandSucc, wadaGen_of_ne j hij1 hij2,
          wadaGen_of_ne i hij4 hij5, hjs, his, sq, map_mul, map_inv]; rw [hs]; group
      · have hk2' : k ≠ strand j := hs ▸ hk2
        simp only [wadaAut_of, wadaGen_of_ne i hk1 hk2, wadaGen_of_ne j hk2' hk3]

/-- Adjacent elementary Wada automorphisms satisfy the braid relation in
`MulAut (FreeGroup (Fin n))`. -/
theorem wadaAut_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    wadaAut i * wadaAut j * wadaAut i = wadaAut j * wadaAut i * wadaAut j := by
  rcases h with hij | hji
  · exact wadaAut_braid_of_succ hij
  · exact (wadaAut_braid_of_succ hji).symm

/-- Wada's representation of `TauCeti.BraidGroup n` by automorphisms of `FreeGroup (Fin n)`. -/
def wadaRep (n : ℕ) : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  lift wadaAut (fun h ↦ wadaAut_comm h) (fun h ↦ wadaAut_braid h)

/-- Definitional formula for `PaperLib.BraidGroup.wadaRep n` via `TauCeti.BraidGroup.lift`. -/
lemma wadaRep_def (n : ℕ) :
    wadaRep n = lift wadaAut (fun h ↦ wadaAut_comm h) (fun h ↦ wadaAut_braid h) := (rfl)

/-- `PaperLib.BraidGroup.wadaRep n` sends each elementary crossing `sigma i` to
`PaperLib.BraidGroup.wadaAut i`. -/
@[simp, grind =] theorem wadaRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    wadaRep n (sigma i) = wadaAut i := by rw [wadaRep_def, lift_sigma]

/-- Under `PaperLib.BraidGroup.wadaRep n`, `sigma i` maps `of (strand i)` to
`of (strand i)^2 * of (strandSucc i)`. -/
@[grind =] theorem wadaRep_sigma_strand {n : ℕ} (i : Fin (n - 1)) :
    wadaRep n (sigma i) (FreeGroup.of (strand i)) =
      FreeGroup.of (strand i) ^ 2 * FreeGroup.of (strandSucc i) := by
  rw [wadaRep_sigma, wadaAut_of, wadaGen_strand]

/-- Under `PaperLib.BraidGroup.wadaRep n`, `sigma i` maps `of (strandSucc i)` to
`(of (strandSucc i))⁻¹ * (of (strand i))⁻¹ * of (strandSucc i)`. -/
@[grind =] theorem wadaRep_sigma_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    wadaRep n (sigma i) (FreeGroup.of (strandSucc i)) = (FreeGroup.of (strandSucc i))⁻¹ *
      (FreeGroup.of (strand i))⁻¹ * FreeGroup.of (strandSucc i) := by
  rw [wadaRep_sigma, wadaAut_of, wadaGen_strandSucc]

/-- Under `PaperLib.BraidGroup.wadaRep n`, `sigma i` fixes `of k` whenever `k ≠ strand i` and
`k ≠ strandSucc i`. -/
@[grind =] theorem wadaRep_sigma_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    wadaRep n (sigma i) (FreeGroup.of k) = FreeGroup.of k := by
  rw [wadaRep_sigma, wadaAut_of, wadaGen_of_ne i hk₁ hk₂]

/-- Under `PaperLib.BraidGroup.wadaRep n`, `(sigma i)⁻¹` maps `of (strand i)` to
`of (strand i) * (of (strandSucc i))⁻¹ * (of (strand i))⁻¹`. -/
theorem wadaRep_inv_sigma_strand {n : ℕ} (i : Fin (n - 1)) :
    wadaRep n (sigma i)⁻¹ (FreeGroup.of (strand i)) = FreeGroup.of (strand i) *
      (FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹ := by
  rw [map_inv, wadaRep_sigma, MulAut.inv_def, wadaAut_symm_of, wadaInvGen_strand]

/-- Under `PaperLib.BraidGroup.wadaRep n`, `(sigma i)⁻¹` maps `of (strandSucc i)` to
`of (strand i) * of (strandSucc i) ^ 2`. -/
theorem wadaRep_inv_sigma_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    wadaRep n (sigma i)⁻¹ (FreeGroup.of (strandSucc i)) =
      FreeGroup.of (strand i) * FreeGroup.of (strandSucc i) ^ 2 := by
  rw [map_inv, wadaRep_sigma, MulAut.inv_def, wadaAut_symm_of, wadaInvGen_strandSucc]

/-- Under `PaperLib.BraidGroup.wadaRep n`, `(sigma i)⁻¹` fixes `of k` whenever `k ≠ strand i` and
`k ≠ strandSucc i`. -/
theorem wadaRep_inv_sigma_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk₁ : k ≠ strand i) (hk₂ : k ≠ strandSucc i) :
    wadaRep n (sigma i)⁻¹ (FreeGroup.of k) = FreeGroup.of k := by
  rw [map_inv, wadaRep_sigma, MulAut.inv_def, wadaAut_symm_of, wadaInvGen_of_ne i hk₁ hk₂]

private def totalExpHom (n : ℕ) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1

/-- Every elementary braid acts nontrivially under `PaperLib.BraidGroup.wadaRep`. -/
theorem wadaRep_sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : wadaRep n (sigma i) ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : MulAut (FreeGroup (Fin n)) ↦
    Multiplicative.toAdd (totalExpHom n (φ (FreeGroup.of (strand i))))) h
  rw [wadaRep_sigma_strand, MulAut.one_apply, sq] at h1
  simp only [totalExpHom, map_mul, FreeGroup.lift_apply_of, toAdd_mul, toAdd_ofAdd] at h1; omega

/-- Non-vacuity witness on two strands: `PaperLib.BraidGroup.wadaRep 2 (sigma 0)` is nontrivial. -/
theorem wadaRep_two_sigma_zero_ne_one : wadaRep 2 (sigma 0) ≠ 1 := wadaRep_sigma_ne_one 0

/-- Non-vacuity witness on three strands: `PaperLib.BraidGroup.wadaRep 3 (sigma 0)` and
`PaperLib.BraidGroup.wadaRep 3 (sigma 1)` do not commute in `MulAut (FreeGroup (Fin 3))`. -/
theorem wadaRep_three_not_commute : ¬ Commute (wadaRep 3 (sigma 0)) (wadaRep 3 (sigma 1)) := by
  intro hcomm
  have h1 := congrArg (fun φ : MulAut (FreeGroup (Fin 3)) ↦ φ (FreeGroup.of 0)) hcomm.eq
  have hs0 : strand (n := 3) 0 = 0 := Fin.ext (by simp)
  have hss0 : strandSucc (n := 3) 0 = 1 := Fin.ext (by simp)
  have hs1 : strand (n := 3) 1 = 1 := Fin.ext (by simp)
  have h0_ne1 : (0 : Fin 3) ≠ strand (n := 3) 1 := Fin.ne_of_val_ne (by simp)
  have h0_ne2 : (0 : Fin 3) ≠ strandSucc (n := 3) 1 := Fin.ne_of_val_ne (by simp)
  rw [MulAut.mul_apply, MulAut.mul_apply, wadaRep_sigma_of_ne 1 h0_ne1 h0_ne2, ← hs0,
    wadaRep_sigma_strand, hs0, hss0, map_mul, map_pow, wadaRep_sigma_of_ne 1 h0_ne1 h0_ne2,
    ← hs1, wadaRep_sigma_strand] at h1
  have h2 := congrArg (fun w ↦ Multiplicative.toAdd (totalExpHom 3 w)) h1
  simp only [totalExpHom, sq, map_mul, FreeGroup.lift_apply_of, toAdd_mul, toAdd_ofAdd] at h2; omega

private lemma wadaRep_castSuccHom_sigma_map_castSucc {n : ℕ} (i : Fin (n - 1))
    (w : FreeGroup (Fin n)) :
    wadaRep (n + 1) (castSuccHom n (sigma i)) (FreeGroup.map Fin.castSucc w) =
      FreeGroup.map Fin.castSucc (wadaRep n (sigma i) w) := by
  suffices ((wadaRep (n + 1) (castSuccHom n (sigma i))).toMonoidHom).comp
      (FreeGroup.map Fin.castSucc) =
      (FreeGroup.map Fin.castSucc).comp (wadaRep n (sigma i)).toMonoidHom from
    DFunLike.congr_fun this w
  ext k; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.map.of,
    castSuccHom_sigma]
  set j : Fin ((n + 1) - 1) := ⟨i.1, by omega⟩
  have hL : (strand i).castSucc = strand j := Fin.ext (by simp [j])
  have hR : (strandSucc i).castSucc = strandSucc j := Fin.ext (by simp [j])
  by_cases hk₁ : k = strand i
  · subst hk₁; simp [hL, hR]
  · by_cases hk₂ : k = strandSucc i
    · subst hk₂; simp [hR, hL]
    · have hk₁' : k.castSucc ≠ strand j := fun h ↦ hk₁ (Fin.castSucc_inj.mp (h.trans hL.symm))
      have hk₂' : k.castSucc ≠ strandSucc j :=
        fun h ↦ hk₂ (Fin.castSucc_inj.mp (h.trans hR.symm))
      rw [wadaRep_sigma_of_ne j hk₁' hk₂', wadaRep_sigma_of_ne i hk₁ hk₂, FreeGroup.map.of]

/-- Uniform strand inclusion `castSuccHom n` intertwines `PaperLib.BraidGroup.wadaRep` with
`FreeGroup.map Fin.castSucc`. -/
theorem wadaRep_castSuccHom_map_castSucc (n : ℕ) (b : BraidGroup n) (w : FreeGroup (Fin n)) :
    wadaRep (n + 1) (castSuccHom n b) (FreeGroup.map Fin.castSucc w) =
      FreeGroup.map Fin.castSucc (wadaRep n b w) := by
  induction b using sigma_induction_on generalizing w with
  | sigma i => exact wadaRep_castSuccHom_sigma_map_castSucc i w
  | one => simp
  | mul x y ihx ihy => rw [map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ihy, ihx]
  | inv x ihx =>
    rw [map_inv, map_inv, MulAut.inv_def]; refine (MulEquiv.symm_apply_eq _).mpr ?_
    rw [ihx, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

/-- `strandIncl` intertwines `PaperLib.BraidGroup.wadaRep` with `FreeGroup.map Fin.castSucc`. -/
theorem wadaRep_strandIncl_map_castSucc {n : ℕ} (b : BraidGroup (n + 1))
    (w : FreeGroup (Fin (n + 1))) :
    wadaRep (n + 2) (strandIncl b) (FreeGroup.map Fin.castSucc w) =
      FreeGroup.map Fin.castSucc (wadaRep (n + 1) b w) := by
  rw [← castSuccHom_succ, wadaRep_castSuccHom_map_castSucc]

/-- Uniform strand inclusion `castSuccHom n` fixes the newly added generator `of (Fin.last n)`
under `PaperLib.BraidGroup.wadaRep (n + 1)`. -/
@[simp, grind =] theorem wadaRep_castSuccHom_of_last (n : ℕ) (b : BraidGroup n) :
    wadaRep (n + 1) (castSuccHom n b) (FreeGroup.of (Fin.last n)) = FreeGroup.of (Fin.last n) := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [castSuccHom_sigma]
    exact wadaRep_sigma_of_ne ⟨i.1, by omega⟩
      (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
  | one => simp
  | mul x y ihx ihy => rw [map_mul, map_mul, MulAut.mul_apply, ihy, ihx]
  | inv x ihx =>
    rw [map_inv, map_inv, MulAut.inv_def]; exact (MulEquiv.symm_apply_eq _).mpr ihx.symm

/-- `strandIncl` fixes the top generator `of (Fin.last (n + 1))` under
`PaperLib.BraidGroup.wadaRep (n + 2)`. -/
@[simp, grind =] theorem wadaRep_strandIncl_of_last {n : ℕ} (b : BraidGroup (n + 1)) :
    wadaRep (n + 2) (strandIncl b) (FreeGroup.of (Fin.last (n + 1))) =
      FreeGroup.of (Fin.last (n + 1)) := by
  rw [← castSuccHom_succ, wadaRep_castSuccHom_of_last]

end WadaRep

end PaperLib.BraidGroup

namespace PaperLib.KnotTheory

open TauCeti TauCeti.BraidGroup TauCeti.KnotTheory PaperLib.BraidGroup

/-! ### 2. Unspecialized Fox Jacobian of Elementary Wada Automorphisms -/

section UnspecializedWadaJacobian

/-- Entrywise formula for the unspecialized Fox Jacobian of `PaperLib.BraidGroup.wadaAut i` in
`Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FreeGroup (Fin n)))`. -/
theorem endFoxJacobian_wadaAut_apply {n : ℕ} (i : Fin (n - 1)) (a b : Fin n) :
    endFoxJacobian (RingHom.id _) (wadaAut i).toMonoidHom a b =
      if a = strand i then
        if b = strand i then
          1 + MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (FreeGroup.of (strand i))
        else if b = strandSucc i then
          MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (FreeGroup.of (strand i) ^ 2)
        else 0
      else if a = strandSucc i then
        if b = strand i then
          -MonoidAlgebra.of ℤ (FreeGroup (Fin n))
            ((FreeGroup.of (strandSucc i))⁻¹ * (FreeGroup.of (strand i))⁻¹)
        else if b = strandSucc i then
          -MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (FreeGroup.of (strandSucc i))⁻¹ +
            MonoidAlgebra.of ℤ (FreeGroup (Fin n))
              ((FreeGroup.of (strandSucc i))⁻¹ *
                (FreeGroup.of (strand i))⁻¹)
        else 0
      else if a = b then 1 else 0 := by
  rw [endFoxJacobian_apply, RingHom.id_apply, MulEquiv.coe_toMonoidHom, wadaAut_of]
  have hne := strand_ne_strandSucc i
  by_cases ha₁ : a = strand i
  · subst ha₁; rw [wadaGen_strand, sq, mul_assoc, FreeGroup.foxGroupDeriv_mul,
      FreeGroup.foxGroupDeriv_mul, ite_eq_left rfl]
    by_cases hb₁ : b = strand i
    · subst hb₁; simp [FreeGroup.foxGroupDeriv_of_ne hne.symm]
    · by_cases hb₂ : b = strandSucc i
      · subst hb₂; simp [hb₁, FreeGroup.foxGroupDeriv_of_ne hne, ← sq]
      · simp [hb₁, hb₂, FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₁),
          FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₂)]
  · by_cases ha₂ : a = strandSucc i
    · subst ha₂; rw [wadaGen_strandSucc, mul_assoc, FreeGroup.foxGroupDeriv_mul,
        FreeGroup.foxGroupDeriv_inv, FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_inv,
        ite_eq_right hne.symm, ite_eq_left rfl]
      by_cases hb₁ : b = strand i
      · subst hb₁; simp [FreeGroup.foxGroupDeriv_of_ne hne.symm]
      · by_cases hb₂ : b = strandSucc i
        · subst hb₂; simp [hb₁, FreeGroup.foxGroupDeriv_of_ne hne, _root_.map_mul]
        · simp [hb₁, hb₂, FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₁),
            FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₂)]
    · rw [wadaGen_of_ne i ha₁ ha₂, FreeGroup.foxGroupDeriv_of, ite_eq_right ha₁,
        ite_eq_right ha₂]

end UnspecializedWadaJacobian

/-! ### 3. Alternating Cyclic Specialization and the Wada–Fox Jacobian -/

section WadaFoxJacobian

variable {R : Type*} [Ring R]

/-- Alternating cyclic unit specialization `k ↦ t ^ ((-1)^k)`, sending even indices `k` to `t`
and odd indices `k` to `t⁻¹`. -/
def altCyclicParam (t : Rˣ) (k : ℕ) : Rˣ := if k % 2 = 0 then t else t⁻¹

/-- Defining equation for `PaperLib.KnotTheory.altCyclicParam`. -/
theorem altCyclicParam_def (t : Rˣ) (k : ℕ) :
    altCyclicParam t k = if k % 2 = 0 then t else t⁻¹ := (rfl)

/-- On even indices, `PaperLib.KnotTheory.altCyclicParam t k` evaluates to `t`. -/
theorem altCyclicParam_even (t : Rˣ) {k : ℕ} (hk : Even k) : altCyclicParam t k = t := by
  rw [altCyclicParam_def, Nat.even_iff.mp hk, ite_eq_left rfl]

/-- On odd indices, `PaperLib.KnotTheory.altCyclicParam t k` evaluates to `t⁻¹`. -/
theorem altCyclicParam_odd (t : Rˣ) {k : ℕ} (hk : Odd k) : altCyclicParam t k = t⁻¹ := by
  have hmod : k % 2 ≠ 0 := by rw [Nat.odd_iff.mp hk]; decide
  rw [altCyclicParam_def, ite_eq_right hmod]

/-- Value of `PaperLib.KnotTheory.altCyclicParam t` at `0`. -/
@[simp, grind =] theorem altCyclicParam_zero (t : Rˣ) :
    altCyclicParam t 0 = t := by simp [altCyclicParam_def]

/-- Value of `PaperLib.KnotTheory.altCyclicParam t` at `1`. -/
@[grind =] theorem altCyclicParam_one (t : Rˣ) :
    altCyclicParam t 1 = t⁻¹ := by simp [altCyclicParam_def]

/-- Incrementing the index inverts `PaperLib.KnotTheory.altCyclicParam t k`. -/
@[simp, grind =] theorem altCyclicParam_succ (t : Rˣ) (k : ℕ) :
    altCyclicParam t (k + 1) = (altCyclicParam t k)⁻¹ := by
  rw [altCyclicParam_def, altCyclicParam_def]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]

/-- Adjacent alternating cyclic parameters are left inverses of each other. -/
theorem altCyclicParam_mul_succ (t : Rˣ) (k : ℕ) :
    altCyclicParam t k * altCyclicParam t (k + 1) = 1 := by rw [altCyclicParam_succ, mul_inv_cancel]

/-- Adjacent alternating cyclic parameters are right inverses of each other. -/
theorem altCyclicParam_succ_mul (t : Rˣ) (k : ℕ) :
    altCyclicParam t (k + 1) * altCyclicParam t k = 1 := by rw [altCyclicParam_succ, inv_mul_cancel]

/-- The alternating cyclic group homomorphism `FreeGroup (Fin n) →* Rˣ` sending
`FreeGroup.of k ↦ PaperLib.KnotTheory.altCyclicParam t k.val`. -/
def altCyclicGroupHom (n : ℕ) (t : Rˣ) : FreeGroup (Fin n) →* Rˣ :=
  FreeGroup.lift fun k ↦ altCyclicParam t k.val

/-- Defining equation for `PaperLib.KnotTheory.altCyclicGroupHom` via `FreeGroup.lift`. -/
theorem altCyclicGroupHom_def (n : ℕ) (t : Rˣ) :
    altCyclicGroupHom n t = FreeGroup.lift fun k ↦ altCyclicParam t k.val := (rfl)

/-- Evaluation of `PaperLib.KnotTheory.altCyclicGroupHom` on a standard free generator
`FreeGroup.of k`. -/
@[simp, grind =] theorem altCyclicGroupHom_of (n : ℕ) (t : Rˣ) (k : Fin n) :
    altCyclicGroupHom n t (FreeGroup.of k) = altCyclicParam t k.val := by
  rw [altCyclicGroupHom_def, FreeGroup.lift_apply_of]

/-- The alternating cyclic group-ring specialization `ℤ[FreeGroup (Fin n)] →+* R` extending
`Units.coeHom R ∘ PaperLib.KnotTheory.altCyclicGroupHom n t`. -/
noncomputable def altCyclicRingHom (n : ℕ) (t : Rˣ) : MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R :=
  (MonoidAlgebra.lift ℤ R (FreeGroup (Fin n))
    ((Units.coeHom R).comp (altCyclicGroupHom n t))).toRingHom

/-- Defining equation for `PaperLib.KnotTheory.altCyclicRingHom` via `MonoidAlgebra.lift`. -/
theorem altCyclicRingHom_def (n : ℕ) (t : Rˣ) :
    altCyclicRingHom n t = (MonoidAlgebra.lift ℤ R (FreeGroup (Fin n))
      ((Units.coeHom R).comp (altCyclicGroupHom n t))).toRingHom := (rfl)

/-- Evaluation of `PaperLib.KnotTheory.altCyclicRingHom` on a group basis element
`MonoidAlgebra.of ℤ _ w`. -/
@[grind =] theorem altCyclicRingHom_of (n : ℕ) (t : Rˣ) (w : FreeGroup (Fin n)) :
    altCyclicRingHom n t (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) w) =
      (altCyclicGroupHom n t w : R) := by simp [altCyclicRingHom_def]

/-- Evaluation of `PaperLib.KnotTheory.altCyclicRingHom` on a monomial
`MonoidAlgebra.single w c`. -/
@[simp, grind =] theorem altCyclicRingHom_single (n : ℕ) (t : Rˣ) (w : FreeGroup (Fin n))
    (c : ℤ) : altCyclicRingHom n t (MonoidAlgebra.single w c) =
      c • (altCyclicGroupHom n t w : R) := by simp [altCyclicRingHom_def]

/-- Every braid `b : BraidGroup n` preserves `PaperLib.KnotTheory.altCyclicGroupHom n t` under
`PaperLib.BraidGroup.wadaRep n`. -/
@[simp, grind =] theorem altCyclicGroupHom_wadaRep (n : ℕ) (t : Rˣ) (b : BraidGroup n)
    (w : FreeGroup (Fin n)) :
    altCyclicGroupHom n t (wadaRep n b w) = altCyclicGroupHom n t w := by
  induction b using sigma_induction_on generalizing w with
  | sigma i =>
    refine DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun k ↦ ?_ :
      (altCyclicGroupHom n t).comp (wadaRep n (sigma i)).toMonoidHom =
        altCyclicGroupHom n t) w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, wadaRep_sigma,
      wadaAut_of, altCyclicGroupHom_of]
    by_cases hk₁ : k = strand i
    · subst hk₁; simp only [wadaGen_strand, sq, map_mul, altCyclicGroupHom_of,
        val_strand, val_strandSucc, altCyclicParam_succ, mul_assoc,
        mul_inv_cancel, mul_one]
    · by_cases hk₂ : k = strandSucc i
      · subst hk₂; simp only [wadaGen_strandSucc, map_mul, map_inv,
          altCyclicGroupHom_of, val_strandSucc, val_strand,
          altCyclicParam_succ, inv_inv, mul_inv_cancel, one_mul]
      · simp [wadaGen_of_ne i hk₁ hk₂]
  | one => simp
  | mul x y ihx ihy => rw [map_mul, MulAut.mul_apply, ihx, ihy]
  | inv x ihx =>
    rw [map_inv, MulAut.inv_def]; exact (ihx ((wadaRep n x).symm w)).symm.trans (by simp)

/-- Every braid `b : BraidGroup n` preserves `PaperLib.KnotTheory.altCyclicRingHom n t` under the
induced group-ring automorphism of `ℤ[FreeGroup (Fin n)]`. -/
@[grind =] theorem altCyclicRingHom_mapDomain_wadaRep (n : ℕ) (t : Rˣ) (b : BraidGroup n)
    (u : MonoidAlgebra ℤ (FreeGroup (Fin n))) : altCyclicRingHom n t
      (MonoidAlgebra.mapDomainRingHom ℤ (wadaRep n b).toMonoidHom u) =
      altCyclicRingHom n t u := by
  have h : (altCyclicRingHom n t).comp
      (MonoidAlgebra.mapDomainRingHom ℤ (wadaRep n b).toMonoidHom) =
      altCyclicRingHom n t :=
    MonoidAlgebra.ringHom_ext (fun _ ↦ by simp) fun g ↦ by
      rw [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        altCyclicRingHom_single, altCyclicRingHom_single, MulEquiv.coe_toMonoidHom,
        altCyclicGroupHom_wadaRep]
  exact RingHom.congr_fun h u

/-- Coerced `MonoidAlgebra.mapDomain` form of
`PaperLib.KnotTheory.altCyclicRingHom_mapDomain_wadaRep`. -/
@[simp, grind =] theorem altCyclicRingHom_mapDomain_coe_wadaRep (n : ℕ) (t : Rˣ)
    (b : BraidGroup n) (u : MonoidAlgebra ℤ (FreeGroup (Fin n))) :
    altCyclicRingHom n t (MonoidAlgebra.mapDomain (wadaRep n b) u) =
      altCyclicRingHom n t u := altCyclicRingHom_mapDomain_wadaRep n t b u

/-- The Wada–Fox Jacobian matrix `W_{n, t}(b) ∈ M_n(R)` of `b : BraidGroup n` at `t : Rˣ`. -/
noncomputable def wadaFoxJacobian (n : ℕ) (t : Rˣ) (b : BraidGroup n) : Matrix (Fin n) (Fin n) R :=
  endFoxJacobian (altCyclicRingHom n t) (wadaRep n b).toMonoidHom

/-- Defining equation for `PaperLib.KnotTheory.wadaFoxJacobian` via `endFoxJacobian`. -/
theorem wadaFoxJacobian_def (n : ℕ) (t : Rˣ) (b : BraidGroup n) : wadaFoxJacobian n t b =
    endFoxJacobian (altCyclicRingHom n t) (wadaRep n b).toMonoidHom := (rfl)

/-- Entrywise evaluation of `PaperLib.KnotTheory.wadaFoxJacobian n t b` at `(a, c)`. -/
@[simp, grind =] theorem wadaFoxJacobian_apply (n : ℕ) (t : Rˣ) (b : BraidGroup n) (a c : Fin n) :
    wadaFoxJacobian n t b a c = altCyclicRingHom n t
      (FreeGroup.foxGroupDeriv c (wadaRep n b (FreeGroup.of a))) := by
  rw [wadaFoxJacobian_def, endFoxJacobian_apply, MulEquiv.coe_toMonoidHom]

/-- The Wada–Fox Jacobian of `1 : BraidGroup n` is `1`. -/
@[simp, grind =] theorem wadaFoxJacobian_one (n : ℕ) (t : Rˣ) : wadaFoxJacobian n t 1 = 1 := by
  rw [wadaFoxJacobian_def, show (wadaRep n 1).toMonoidHom = .id _ from
    MonoidHom.ext fun _ ↦ by simp, endFoxJacobian_id]

/-- Contravariant multiplicativity:
`wadaFoxJacobian n t (b₁ * b₂) = wadaFoxJacobian n t b₂ * wadaFoxJacobian n t b₁`. -/
theorem wadaFoxJacobian_mul (n : ℕ) (t : Rˣ) (b₁ b₂ : BraidGroup n) :
    wadaFoxJacobian n t (b₁ * b₂) = wadaFoxJacobian n t b₂ * wadaFoxJacobian n t b₁ := by
  rw [wadaFoxJacobian_def, show (wadaRep n (b₁ * b₂)).toMonoidHom =
      (wadaRep n b₁).toMonoidHom.comp (wadaRep n b₂).toMonoidHom from
    MonoidHom.ext fun _ ↦ by rw [map_mul]; rfl, endFoxJacobian_comp,
    show (altCyclicRingHom n t).comp
        (MonoidAlgebra.mapDomainRingHom ℤ (wadaRep n b₁).toMonoidHom) =
      altCyclicRingHom n t from
    RingHom.ext (altCyclicRingHom_mapDomain_wadaRep n t b₁),
    ← wadaFoxJacobian_def, ← wadaFoxJacobian_def]

/-- Explicit entrywise formula for `PaperLib.KnotTheory.wadaFoxJacobian n t (sigma i)` over any
ring `R`. -/
theorem wadaFoxJacobian_sigma_apply (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) (a b : Fin n) :
    wadaFoxJacobian n t (sigma i) a b =
      if a = strand i then
        if b = strand i then 1 + (altCyclicParam t i.1 : R)
        else if b = strandSucc i then (altCyclicParam t i.1 : R) ^ 2
        else 0
      else if a = strandSucc i then
        if b = strand i then -1
        else if b = strandSucc i then 1 - (altCyclicParam t i.1 : R)
        else 0
      else if a = b then 1 else 0 := by
  have hlink : wadaFoxJacobian n t (sigma i) a b = altCyclicRingHom n t
      (endFoxJacobian (RingHom.id _) (wadaAut i).toMonoidHom a b) := by
    rw [wadaFoxJacobian_apply, wadaRep_sigma, endFoxJacobian_apply,
      RingHom.id_apply, MulEquiv.coe_toMonoidHom]
  rw [hlink, endFoxJacobian_wadaAut_apply]
  have hu : altCyclicGroupHom n t ((FreeGroup.of (strandSucc i))⁻¹ *
      (FreeGroup.of (strand i))⁻¹) = 1 := by simp
  split_ifs <;> simp [hu, sub_eq_neg_add]

/-- Explicit entrywise formula for `PaperLib.KnotTheory.wadaFoxJacobian n t (sigma i)⁻¹` over any
ring `R`. -/
theorem wadaFoxJacobian_inv_sigma_apply (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) (a b : Fin n) :
    wadaFoxJacobian n t (sigma i)⁻¹ a b =
      if a = strand i then
        if b = strand i then 1 - (altCyclicParam t i.1 : R)
        else if b = strandSucc i then -((altCyclicParam t i.1 : R) ^ 2)
        else 0
      else if a = strandSucc i then
        if b = strand i then 1
        else if b = strandSucc i then 1 + (altCyclicParam t i.1 : R)
        else 0
      else if a = b then 1 else 0 := by
  rw [wadaFoxJacobian_apply]; have hne := strand_ne_strandSucc i
  by_cases ha₁ : a = strand i
  · subst ha₁; rw [wadaRep_inv_sigma_strand, mul_assoc, FreeGroup.foxGroupDeriv_mul,
      FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_inv, FreeGroup.foxGroupDeriv_inv,
      ite_eq_left rfl]
    by_cases hb₁ : b = strand i
    · subst hb₁; simp [FreeGroup.foxGroupDeriv_of_ne hne.symm, sub_eq_add_neg]
    · by_cases hb₂ : b = strandSucc i
      · subst hb₂; simp [hb₁, FreeGroup.foxGroupDeriv_of_ne hne, sq]
      · simp [hb₁, hb₂, FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₁),
          FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₂)]
  · by_cases ha₂ : a = strandSucc i
    · subst ha₂; rw [wadaRep_inv_sigma_strandSucc, sq, ← mul_assoc,
        FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_mul, ite_eq_right hne.symm,
        ite_eq_left rfl]
      by_cases hb₁ : b = strand i
      · subst hb₁; simp [FreeGroup.foxGroupDeriv_of_ne hne.symm]
      · by_cases hb₂ : b = strandSucc i
        · subst hb₂; simp [hb₁, FreeGroup.foxGroupDeriv_of_ne hne, add_comm]
        · simp [hb₁, hb₂, FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₁),
            FreeGroup.foxGroupDeriv_of_ne (Ne.symm hb₂)]
    · rw [wadaRep_inv_sigma_of_ne i ha₁ ha₂, FreeGroup.foxGroupDeriv_of,
        ite_eq_right ha₁, ite_eq_right ha₂]
      by_cases hab : a = b <;> simp [hab]

/-- Non-vacuity witness: over any nontrivial ring `R`,
`PaperLib.KnotTheory.wadaFoxJacobian 2 t (sigma 0) ≠ 1`. -/
theorem wadaFoxJacobian_two_sigma_zero_ne_one [Nontrivial R] (t : Rˣ) :
    wadaFoxJacobian 2 t (sigma 0) ≠ 1 := by
  intro h; have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) h
  rw [wadaFoxJacobian_sigma_apply] at h10
  have hs0 : strand (n := 2) 0 = 0 := Fin.ext (by simp)
  have hss0 : strandSucc (n := 2) 0 = 1 := Fin.ext (by simp)
  simp only [hs0, hss0, one_ne_zero, ↓reduceIte, Matrix.one_apply] at h10
  exact one_ne_zero (neg_eq_zero.mp h10)
end WadaFoxJacobian
section BaseChange
variable {R S : Type*} [Ring R] [Ring S]
/-- Base change of `PaperLib.KnotTheory.altCyclicParam` along a ring homomorphism `φ : R →+* S`. -/
theorem map_altCyclicParam (φ : R →+* S) (t : Rˣ) (k : ℕ) :
    Units.map φ.toMonoidHom (altCyclicParam t k) =
      altCyclicParam (Units.map φ.toMonoidHom t) k := by
  rw [altCyclicParam_def, altCyclicParam_def]; split_ifs <;> simp

/-- Functoriality of `PaperLib.KnotTheory.altCyclicGroupHom` along a ring homomorphism
`φ : R →+* S`. -/
theorem map_altCyclicGroupHom (φ : R →+* S) (n : ℕ) (t : Rˣ) (w : FreeGroup (Fin n)) :
    Units.map φ.toMonoidHom (altCyclicGroupHom n t w) =
      altCyclicGroupHom n (Units.map φ.toMonoidHom t) w :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((Units.map φ.toMonoidHom).comp (altCyclicGroupHom n t))
    (altCyclicGroupHom n (Units.map φ.toMonoidHom t)) fun k ↦ by
      simp only [MonoidHom.comp_apply, altCyclicGroupHom_of]
      exact map_altCyclicParam φ t k.val) w

/-- Composition of `PaperLib.KnotTheory.altCyclicRingHom n t` with a ring homomorphism
`φ : R →+* S`. -/
@[simp] theorem comp_altCyclicRingHom (φ : R →+* S) (n : ℕ) (t : Rˣ) :
    φ.comp (altCyclicRingHom n t) = altCyclicRingHom n (Units.map φ.toMonoidHom t) :=
  MonoidAlgebra.ringHom_ext (fun _ ↦ by simp) fun w ↦ by
    rw [RingHom.comp_apply, ← MonoidAlgebra.of_apply, altCyclicRingHom_of, altCyclicRingHom_of]
    exact congrArg Units.val (map_altCyclicGroupHom φ n t w)

/-- Functoriality (scalar base change) of `PaperLib.KnotTheory.wadaFoxJacobian` along
`φ : R →+* S`. -/
@[simp, grind =] theorem map_wadaFoxJacobian (φ : R →+* S) (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    (wadaFoxJacobian n t b).map φ = wadaFoxJacobian n (Units.map φ.toMonoidHom t) b := by
  ext a c; rw [Matrix.map_apply, wadaFoxJacobian_apply, wadaFoxJacobian_apply,
    ← RingHom.comp_apply, comp_altCyclicRingHom]

/-- Scalar base change for `PaperLib.KnotTheory.wadaFoxJacobian` when `φ (t : R) = (t' : S)`. -/
theorem map_wadaFoxJacobian_of_eq (φ : R →+* S) (n : ℕ) {t : Rˣ} {t' : Sˣ}
    (ht : φ (t : R) = (t' : S)) (b : BraidGroup n) :
    (wadaFoxJacobian n t b).map φ = wadaFoxJacobian n t' b := by
  have hu : Units.map φ.toMonoidHom t = t' := Units.ext ht; rw [map_wadaFoxJacobian, hu]

end BaseChange

end PaperLib.KnotTheory
