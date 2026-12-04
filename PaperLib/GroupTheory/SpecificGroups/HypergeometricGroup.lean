module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.GroupTheory.FreeGroup.TransvectionPingPong

/-!
# Levelt Presentations, Pseudo-Reflections, and Hypergeometric Ping-Pong

This module develops the algebraic Levelt monodromy presentation, rank-one
pseudo-reflection structure at $1$, and transvection ping-pong free-subgroup criteria
for hypergeometric monodromy groups $\mathcal{H}_{d+1}(f, g) \le \mathrm{GL}_{d+1}(R)$
attached to polynomial pairs $f, g \in R[X]$ with unit constant coefficients:

- Over an arbitrary ring `R`, `Matrix.leveltInfty`, `Matrix.leveltZero`, and `Matrix.leveltOne`
  define the Levelt local monodromy triple $(h_0, h_1, h_\infty)$ in `GL (Fin (d + 1)) R` satisfying
  all three cyclic loop relations $h_\infty h_1 h_0 = h_1 h_0 h_\infty = h_0 h_\infty h_1 = 1$ and
  generating the hypergeometric subgroup `Matrix.hypergeometricGroup`. Because `companion (d + 1) f`
  and `companion (d + 1) g` agree on their first `d` columns (`Matrix.companion_sub_companion`), the
  local monodromy `leveltOne` acts as the rank-one pseudo-reflection
  `1 - vecMulVec (hypergeometricReflVec d f g hf) (Pi.single (Fin.last d) 1)` fixing the
  codimension-one coordinate hyperplane `x (Fin.last d) = 0`.
- Over a commutative ring `R`, `leveltOne` has determinant `(hf.unit⁻¹ : R) * g.coeff 0`
  (`Matrix.det_leveltOne`), specializes when `f.coeff 0 = g.coeff 0` to the unipotent rank-one
  transvection `Matrix.transvectionByVec`
  (`Matrix.leveltOne_eq_transvectionByVec_of_coeff_zero_eq`), and specializes when
  `f.coeff 0 = -g.coeff 0` to an involutive reflection of determinant `-1`
  (`Matrix.det_leveltOne_of_coeff_zero_eq_neg`, `Matrix.leveltOne_sq_eq_one_of_coeff_zero_eq_neg`).
- In ambient dimension `d + 2` under `f.coeff 0 = g.coeff 0`, the cross-pairings of
  `hypergeometricReflVec (d + 1) f g hf` with `(companion (d + 2) f) ^ (±1)` evaluate explicitly to
  `g.coeff (d + 1) - f.coeff (d + 1)` and `(hf.unit⁻¹ : R) * (f.coeff 1 - g.coeff 1)`. Over a strict
  linearly ordered commutative ring, bounds of size at least `2` on these interior coefficient
  differences force `leveltOne` and `companionGL g * (companionGL f)⁻¹` to freely generate a
  rank-two free subgroup (and arbitrary-rank conjugate free subgroups, with `2 ^ L` positive-word
  growth) inside `hypergeometricGroup`, instantiated on the quintic mirror fourfold pair
  `((X - 1) ^ 4, cyclotomic 5 ℤ)` in `GL (Fin 4) ℤ` alongside the equal-polynomial collapse
  `leveltOne d f f hf hf = 1`.

## Main declarations

- `Matrix.leveltInfty`, `Matrix.leveltZero`, `Matrix.leveltOne`, `Matrix.hypergeometricGroup`,
  `Matrix.hypergeometricReflVec`: Levelt local monodromy generators in `GL (Fin (d + 1)) R`, the
  hypergeometric monodromy subgroup, and the reflection vector in `Fin (d + 1) → R`.
- `Matrix.leveltInfty_mul_leveltOne_mul_leveltZero`,
  `Matrix.closure_leveltTriple_eq_hypergeometricGroup`,
  `Matrix.closure_leveltInfty_leveltOne_eq_hypergeometricGroup`: cyclic monodromy loop relations and
  subgroup generation identities.
- `Matrix.companion_sub_companion`, `Matrix.coe_leveltOne_eq_one_sub_vecMulVec`,
  `Matrix.hypergeometricReflVec_castSucc`, `Matrix.hypergeometricReflVec_last`,
  `Matrix.leveltOne_smul_of_last_eq_zero`, `Matrix.det_leveltOne`: rank-one pseudo-reflection form,
  explicit reflection-vector coordinates, fixed hyperplane, and determinant.
- `Matrix.leveltOne_eq_transvectionByVec_of_coeff_zero_eq`,
  `Matrix.det_leveltOne_of_coeff_zero_eq_neg`, `Matrix.leveltOne_sq_eq_one_of_coeff_zero_eq_neg`:
  unipotent transvection (`f.coeff 0 = g.coeff 0`) and involutive reflection
  (`f.coeff 0 = -g.coeff 0`) regimes.
- `Matrix.companion_mulVec_hypergeometricReflVec_last`,
  `Matrix.companionInv_mulVec_hypergeometricReflVec_last`,
  `Matrix.injective_freeGroup_lift_hypergeometric`,
  `Matrix.injective_freeGroup_lift_conj_hypergeometric`,
  `Matrix.injective_freeGroup_lift_hypergeometric_of_coeff_zero_eq_one`,
  `Matrix.natCard_range_boolWord_hypergeometric`: exact extreme-coefficient pairings, free-subgroup
  ping-pong criteria, and `2 ^ L` positive-word growth in `hypergeometricGroup`.
- `Matrix.injective_freeGroup_lift_quinticMirror`, `Matrix.natCard_range_boolWord_quinticMirror`,
  `Matrix.orderOf_leveltZero_quinticMirror`, `Matrix.leveltOne_self`,
  `Matrix.not_injective_freeGroup_lift_hypergeometric_self`: quintic mirror fourfold arithmetic
  witnesses in `GL (Fin 4) ℤ` and equal-polynomial degeneracy.
-/

public section

open Polynomial Matrix

namespace PaperLib.Matrix

section Ring

variable {R : Type*} [Ring R]

/-- The local monodromy generator at $\infty$ in Levelt's presentation over a ring `R`, defined as
`Matrix.companionGL d f hf` in `GL (Fin (d + 1)) R`. -/
@[expose]
noncomputable def leveltInfty (d : ℕ) (f : R[X]) (hf : IsUnit (f.coeff 0)) : GL (Fin (d + 1)) R :=
  companionGL d f hf

/-- Definitional unfolding of `Matrix.leveltInfty`. -/
lemma leveltInfty_def (d : ℕ) (f : R[X]) (hf : IsUnit (f.coeff 0)) :
    leveltInfty d f hf = companionGL d f hf :=
  rfl

/-- Coercing `Matrix.leveltInfty d f hf` to a matrix recovers `Matrix.companion (d + 1) f`. -/
@[simp, grind =]
lemma coe_leveltInfty (d : ℕ) (f : R[X]) (hf : IsUnit (f.coeff 0)) :
    (leveltInfty d f hf : Matrix (Fin (d + 1)) (Fin (d + 1)) R) = companion (d + 1) f := by
  rw [leveltInfty_def, coe_companionGL]

/-- Coercing `(Matrix.leveltInfty d f hf)⁻¹` to a matrix recovers
`Matrix.companionInv d f hf.unit`. -/
@[simp]
lemma coe_leveltInfty_inv (d : ℕ) (f : R[X]) (hf : IsUnit (f.coeff 0)) :
    (↑(leveltInfty d f hf)⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) =
      companionInv d f hf.unit := by
  rw [leveltInfty_def, coe_companionGL_inv]

/-- The local monodromy generator at $0$ in Levelt's presentation over a ring `R`, defined as the
inverse `(Matrix.companionGL d g hg)⁻¹` in `GL (Fin (d + 1)) R`. -/
@[expose]
noncomputable def leveltZero (d : ℕ) (g : R[X]) (hg : IsUnit (g.coeff 0)) : GL (Fin (d + 1)) R :=
  (companionGL d g hg)⁻¹

/-- Definitional unfolding of `Matrix.leveltZero`. -/
lemma leveltZero_def (d : ℕ) (g : R[X]) (hg : IsUnit (g.coeff 0)) :
    leveltZero d g hg = (companionGL d g hg)⁻¹ :=
  rfl

/-- Coercing `Matrix.leveltZero d g hg` to a matrix recovers `Matrix.companionInv d g hg.unit`. -/
@[simp, grind =]
lemma coe_leveltZero (d : ℕ) (g : R[X]) (hg : IsUnit (g.coeff 0)) :
    (leveltZero d g hg : Matrix (Fin (d + 1)) (Fin (d + 1)) R) = companionInv d g hg.unit := by
  rw [leveltZero_def, coe_companionGL_inv]

/-- Inverting `Matrix.leveltZero d g hg` in `GL (Fin (d + 1)) R` recovers
`Matrix.companionGL d g hg`. -/
@[simp]
lemma leveltZero_inv (d : ℕ) (g : R[X]) (hg : IsUnit (g.coeff 0)) :
    (leveltZero d g hg)⁻¹ = companionGL d g hg := by
  rw [leveltZero_def, inv_inv]

/-- The local monodromy generator at $1$ in Levelt's presentation over a ring `R`, defined as
`(Matrix.companionGL d f hf)⁻¹ * Matrix.companionGL d g hg` in `GL (Fin (d + 1)) R`. -/
@[expose]
noncomputable def leveltOne (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) : GL (Fin (d + 1)) R :=
  (companionGL d f hf)⁻¹ * companionGL d g hg

/-- Definitional unfolding of `Matrix.leveltOne`. -/
lemma leveltOne_def (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) :
    leveltOne d f g hf hg = (companionGL d f hf)⁻¹ * companionGL d g hg :=
  rfl

/-- Coercing `Matrix.leveltOne d f g hf hg` to a matrix yields
`companionInv d f hf.unit * companion (d + 1) g`. -/
@[simp, grind =]
lemma coe_leveltOne (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) :
    (leveltOne d f g hf hg : Matrix (Fin (d + 1)) (Fin (d + 1)) R) =
      companionInv d f hf.unit * companion (d + 1) g := by
  rw [leveltOne_def, Units.val_mul, coe_companionGL_inv, coe_companionGL]

/-- The hypergeometric monodromy subgroup $\mathcal{H}_{d+1}(f, g) \le \mathrm{GL}_{d+1}(R)$
generated by `Matrix.companionGL d f hf` and `Matrix.companionGL d g hg`. -/
@[expose]
noncomputable def hypergeometricGroup (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) : Subgroup (GL (Fin (d + 1)) R) :=
  Subgroup.closure {companionGL d f hf, companionGL d g hg}

/-- Definitional unfolding of `Matrix.hypergeometricGroup`. -/
lemma hypergeometricGroup_def (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    hypergeometricGroup d f g hf hg =
      Subgroup.closure {companionGL d f hf, companionGL d g hg} :=
  rfl

/-- The first companion generator `companionGL d f hf` belongs to `hypergeometricGroup`. -/
theorem companionGL_left_mem_hypergeometricGroup (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    companionGL d f hf ∈ hypergeometricGroup d f g hf hg := by
  rw [hypergeometricGroup_def]
  exact Subgroup.subset_closure (Set.mem_insert _ _)

/-- The second companion generator `companionGL d g hg` belongs to `hypergeometricGroup`. -/
theorem companionGL_right_mem_hypergeometricGroup (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    companionGL d g hg ∈ hypergeometricGroup d f g hf hg := by
  rw [hypergeometricGroup_def]
  exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The local monodromy generator `leveltInfty d f hf` belongs to `hypergeometricGroup`. -/
theorem leveltInfty_mem_hypergeometricGroup (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    leveltInfty d f hf ∈ hypergeometricGroup d f g hf hg := by
  rw [leveltInfty_def]
  exact companionGL_left_mem_hypergeometricGroup d f g hf hg

/-- The local monodromy generator `leveltZero d g hg` belongs to `hypergeometricGroup`. -/
theorem leveltZero_mem_hypergeometricGroup (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    leveltZero d g hg ∈ hypergeometricGroup d f g hf hg := by
  rw [leveltZero_def]
  exact inv_mem (companionGL_right_mem_hypergeometricGroup d f g hf hg)

/-- The local monodromy generator `leveltOne d f g hf hg` belongs to `hypergeometricGroup`. -/
theorem leveltOne_mem_hypergeometricGroup (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    leveltOne d f g hf hg ∈ hypergeometricGroup d f g hf hg := by
  rw [leveltOne_def]
  exact mul_mem (inv_mem (companionGL_left_mem_hypergeometricGroup d f g hf hg))
    (companionGL_right_mem_hypergeometricGroup d f g hf hg)

/-- The right-quotient companion product `companionGL d g hg * (companionGL d f hf)⁻¹` belongs to
`hypergeometricGroup`. -/
theorem companionGL_mul_companionGL_inv_mem_hypergeometricGroup (d : ℕ) (f g : R[X])
    (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) :
    companionGL d g hg * (companionGL d f hf)⁻¹ ∈ hypergeometricGroup d f g hf hg :=
  mul_mem (companionGL_right_mem_hypergeometricGroup d f g hf hg)
    (inv_mem (companionGL_left_mem_hypergeometricGroup d f g hf hg))

/-- The hypergeometric reflection vector
$u_{f, g} = e_d - C_{d+1}(f)^{-1} C_{d+1}(g) e_d \in R^{d+1}$. -/
@[expose]
noncomputable def hypergeometricReflVec (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0)) :
    Fin (d + 1) → R :=
  Pi.single (Fin.last d) 1 -
    (companionInv d f hf.unit * companion (d + 1) g) *ᵥ Pi.single (Fin.last d) 1

/-- Definitional unfolding of `Matrix.hypergeometricReflVec`. -/
lemma hypergeometricReflVec_def (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0)) :
    hypergeometricReflVec d f g hf =
      Pi.single (Fin.last d) 1 -
        (companionInv d f hf.unit * companion (d + 1) g) *ᵥ Pi.single (Fin.last d) 1 :=
  rfl

/-- Cyclic monodromy loop relation $h_\infty(f) h_1(f, g) h_0(g) = 1$ in `GL (Fin (d + 1)) R`. -/
@[simp]
theorem leveltInfty_mul_leveltOne_mul_leveltZero (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    leveltInfty d f hf * leveltOne d f g hf hg * leveltZero d g hg = 1 := by
  rw [leveltInfty_def, leveltOne_def, leveltZero_def, mul_inv_cancel_left, mul_inv_cancel]

/-- Cyclic monodromy loop relation $h_1(f, g) h_0(g) h_\infty(f) = 1$ in `GL (Fin (d + 1)) R`. -/
@[simp]
theorem leveltOne_mul_leveltZero_mul_leveltInfty (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    leveltOne d f g hf hg * leveltZero d g hg * leveltInfty d f hf = 1 := by
  rw [leveltOne_def, leveltZero_def, leveltInfty_def, mul_inv_cancel_right, inv_mul_cancel]

/-- Cyclic monodromy loop relation $h_0(g) h_\infty(f) h_1(f, g) = 1$ in `GL (Fin (d + 1)) R`. -/
@[simp]
theorem leveltZero_mul_leveltInfty_mul_leveltOne (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    leveltZero d g hg * leveltInfty d f hf * leveltOne d f g hf hg = 1 := by
  rw [leveltZero_def, leveltInfty_def, leveltOne_def, mul_assoc, mul_inv_cancel_left,
    inv_mul_cancel]

/-- Conjugating `leveltOne d f g hf hg` by `leveltInfty d f hf` yields
`companionGL d g hg * (companionGL d f hf)⁻¹`. -/
theorem leveltInfty_mul_leveltOne_mul_leveltInfty_inv (d : ℕ) (f g : R[X])
    (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) :
    leveltInfty d f hf * leveltOne d f g hf hg * (leveltInfty d f hf)⁻¹ =
      companionGL d g hg * (companionGL d f hf)⁻¹ := by
  rw [leveltInfty_def, leveltOne_def, mul_inv_cancel_left]

/-- The pair `{leveltInfty d f hf, leveltOne d f g hf hg}` generates `hypergeometricGroup`. -/
theorem closure_leveltInfty_leveltOne_eq_hypergeometricGroup (d : ℕ) (f g : R[X])
    (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) :
    Subgroup.closure {leveltInfty d f hf, leveltOne d f g hf hg} =
      hypergeometricGroup d f g hf hg := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le, Set.pair_subset_iff]
    exact ⟨leveltInfty_mem_hypergeometricGroup d f g hf hg,
      leveltOne_mem_hypergeometricGroup d f g hf hg⟩
  · rw [hypergeometricGroup_def, Subgroup.closure_le, Set.pair_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [← leveltInfty_def]
      exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have hprod : leveltInfty d f hf * leveltOne d f g hf hg = companionGL d g hg := by
        rw [leveltInfty_def, leveltOne_def, mul_inv_cancel_left]
      rw [← hprod]
      exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- The full Levelt monodromy triple `{leveltZero, leveltOne, leveltInfty}` generates
`hypergeometricGroup`. -/
theorem closure_leveltTriple_eq_hypergeometricGroup (d : ℕ) (f g : R[X])
    (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) :
    Subgroup.closure {leveltZero d g hg, leveltOne d f g hf hg, leveltInfty d f hf} =
      hypergeometricGroup d f g hf hg := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact leveltZero_mem_hypergeometricGroup d f g hf hg
    · exact leveltOne_mem_hypergeometricGroup d f g hf hg
    · exact leveltInfty_mem_hypergeometricGroup d f g hf hg
  · rw [← closure_leveltInfty_leveltOne_eq_hypergeometricGroup]
    refine Subgroup.closure_mono ?_
    rintro x (rfl | rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- Because two Frobenius companion matrices of size `d + 1` agree on their first `d` columns,
their difference is the rank-one matrix `(g_i - f_i) ⊗ e_d`. -/
theorem companion_sub_companion (d : ℕ) (f g : R[X]) :
    companion (d + 1) f - companion (d + 1) g =
      vecMulVec (fun i : Fin (d + 1) ↦ g.coeff i.1 - f.coeff i.1) (Pi.single (Fin.last d) 1) := by
  ext i j
  rw [Matrix.sub_apply, vecMulVec_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · rw [companion_last_apply, companion_last_apply, Pi.single_eq_same, mul_one, neg_sub_neg]
  · rw [companion_castSucc_apply, companion_castSucc_apply, sub_self,
      Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne, mul_zero]

/-- Over any ring `R`, the underlying matrix of `leveltOne d f g hf hg` is the rank-one
pseudo-reflection `1 - vecMulVec (hypergeometricReflVec d f g hf) (Pi.single (Fin.last d) 1)`. -/
theorem coe_leveltOne_eq_one_sub_vecMulVec (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) :
    (leveltOne d f g hf hg : Matrix (Fin (d + 1)) (Fin (d + 1)) R) =
      1 - vecMulVec (hypergeometricReflVec d f g hf) (Pi.single (Fin.last d) 1) := by
  have hw : (fun i : Fin (d + 1) ↦ g.coeff i.1 - f.coeff i.1) =
      companion (d + 1) f *ᵥ Pi.single (Fin.last d) 1 -
        companion (d + 1) g *ᵥ Pi.single (Fin.last d) 1 := by
    rw [companion_mulVec_single_last, companion_mulVec_single_last]
    ext i
    exact (neg_sub_neg (f.coeff i.1) (g.coeff i.1)).symm
  have hu : companionInv d f hf.unit *ᵥ (fun i : Fin (d + 1) ↦ g.coeff i.1 - f.coeff i.1) =
      hypergeometricReflVec d f g hf := by
    rw [hw, mulVec_sub, mulVec_mulVec, companionInv_mul_companion hf.unit_spec.symm, one_mulVec,
      mulVec_mulVec, ← hypergeometricReflVec_def]
  have hsub : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) -
      companionInv d f hf.unit * companion (d + 1) g =
        vecMulVec (hypergeometricReflVec d f g hf) (Pi.single (Fin.last d) 1) := by
    rw [← companionInv_mul_companion (d := d) hf.unit_spec.symm, ← mul_sub,
      companion_sub_companion, mul_vecMulVec, hu]
  rw [coe_leveltOne, ← hsub, sub_sub_cancel]

/-- Explicit non-final coordinates `(0 ≤ i < d)` of `Matrix.hypergeometricReflVec`:
`(u_{f, g})_i = g_{i+1} - f_{i+1} f_0⁻¹ g_0`. -/
theorem hypergeometricReflVec_castSucc (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0))
    (i : Fin d) :
    hypergeometricReflVec d f g hf i.castSucc =
      g.coeff (i.1 + 1) - f.coeff (i.1 + 1) * (↑hf.unit⁻¹ : R) * g.coeff 0 := by
  rw [hypergeometricReflVec_def, Pi.sub_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
    ← mulVec_mulVec, companion_mulVec_single_last, mulVec, dotProduct, Fin.sum_univ_succ]
  have h0 : companionInv d f hf.unit i.castSucc 0 * -g.coeff (0 : Fin (d + 1)).1 =
      f.coeff (i.1 + 1) * (↑hf.unit⁻¹ : R) * g.coeff 0 := by
    rw [companionInv_apply, Fin.val_zero, Fin.val_castSucc, ite_eq_left rfl, ite_eq_left i.2,
      neg_mul, mul_neg, neg_mul, neg_neg]
  have hsum : ∑ k : Fin d,
      companionInv d f hf.unit i.castSucc k.succ * -g.coeff k.succ.1 = -g.coeff (i.1 + 1) := by
    rw [Finset.sum_eq_single i]
    · rw [companionInv_apply, Fin.val_castSucc, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero i.1),
        ite_eq_left rfl, one_mul]
    · intro k _ hki
      have hne : i.1 + 1 ≠ k.1 + 1 := Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne hki.symm)
      rw [companionInv_apply, Fin.val_castSucc, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero k.1),
        ite_eq_right hne, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h0, hsum]
  abel

/-- Explicit final coordinate of `Matrix.hypergeometricReflVec`:
`(u_{f, g})_d = 1 - f_0⁻¹ g_0`. -/
theorem hypergeometricReflVec_last (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0)) :
    hypergeometricReflVec d f g hf (Fin.last d) = 1 - (↑hf.unit⁻¹ : R) * g.coeff 0 := by
  rw [hypergeometricReflVec_def, Pi.sub_apply, Pi.single_eq_same, ← mulVec_mulVec,
    companion_mulVec_single_last, companionInv_mulVec_last, Fin.val_zero, mul_neg, neg_mul,
    neg_neg]

/-- `Matrix.leveltOne` fixes every column vector in the codimension-one coordinate hyperplane
`x (Fin.last d) = 0`. -/
theorem leveltOne_smul_of_last_eq_zero {d : ℕ} {f g : R[X]} (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) {x : Fin (d + 1) → R} (hx : x (Fin.last d) = 0) :
    leveltOne d f g hf hg • x = x := by
  rw [Units.smul_def, smul_eq_mulVec, coe_leveltOne_eq_one_sub_vecMulVec, sub_mulVec, one_mulVec]
  have hzero : vecMulVec (hypergeometricReflVec d f g hf) (Pi.single (Fin.last d) 1) *ᵥ x = 0 := by
    ext i
    rw [Pi.zero_apply, mulVec, dotProduct, Fintype.sum_eq_single (Fin.last d)]
    · rw [hx, mul_zero]
    · intro j hj
      rw [vecMulVec_apply, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
  rw [hzero, sub_zero]

/-- Over any ring `R`, the constant coefficient of `(X - 1) ^ n` is a unit (`(-1) ^ n`). -/
theorem isUnit_X_sub_one_pow_coeff_zero (n : ℕ) : IsUnit (((X - 1 : R[X]) ^ n).coeff 0) := by
  induction n with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.coeff_one_zero]
    exact isUnit_one
  | succ k ih =>
    rw [pow_succ, mul_coeff_zero, coeff_sub, coeff_X_zero, AddMonoidAlgebra.coeff_one_zero,
      zero_sub]
    exact ih.mul isUnit_one.neg

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, the determinant of `Matrix.leveltOne d f g hf hg` equals
`(↑hf.unit⁻¹ : R) * g.coeff 0`. -/
theorem det_leveltOne (d : ℕ) (f g : R[X]) (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) :
    (leveltOne d f g hf hg : Matrix (Fin (d + 1)) (Fin (d + 1)) R).det =
      (↑hf.unit⁻¹ : R) * g.coeff 0 := by
  rw [coe_leveltOne_eq_one_sub_vecMulVec, TauCeti.det_one_sub_vecMulVec, single_dotProduct,
    one_mul, hypergeometricReflVec_last, sub_sub_cancel]

/-- When `f.coeff 0 = g.coeff 0`, the non-final coordinates `(0 ≤ i < d)` of
`Matrix.hypergeometricReflVec` simplify to `g.coeff (i.1 + 1) - f.coeff (i.1 + 1)`. -/
theorem hypergeometricReflVec_castSucc_of_coeff_zero_eq {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (h0 : f.coeff 0 = g.coeff 0) (i : Fin d) :
    hypergeometricReflVec d f g hf i.castSucc = g.coeff (i.1 + 1) - f.coeff (i.1 + 1) := by
  have hg0 : g.coeff 0 = (hf.unit : R) := by
    rw [← h0, hf.unit_spec]
  rw [hypergeometricReflVec_castSucc, hg0, mul_assoc, Units.inv_mul, mul_one]

/-- When `f.coeff 0 = g.coeff 0`, the final coordinate of `Matrix.hypergeometricReflVec`
vanishes. -/
theorem hypergeometricReflVec_last_of_coeff_zero_eq {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (h0 : f.coeff 0 = g.coeff 0) :
    hypergeometricReflVec d f g hf (Fin.last d) = 0 := by
  have hg0 : g.coeff 0 = (hf.unit : R) := by
    rw [← h0, hf.unit_spec]
  rw [hypergeometricReflVec_last, hg0, Units.inv_mul, sub_self]

/-- When `f.coeff 0 = g.coeff 0`, `Matrix.hypergeometricReflVec` pairs to zero with the final
coordinate functional `Pi.single (Fin.last d) 1`. -/
theorem dotProduct_single_last_hypergeometricReflVec_of_coeff_zero_eq {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (h0 : f.coeff 0 = g.coeff 0) :
    Pi.single (Fin.last d) (1 : R) ⬝ᵥ hypergeometricReflVec d f g hf = 0 := by
  rw [single_dotProduct, one_mul, hypergeometricReflVec_last_of_coeff_zero_eq hf h0]

/-- Unipotent transvection regime: when `f.coeff 0 = g.coeff 0`, `Matrix.leveltOne` equals the
rank-one transvection `Matrix.transvectionByVec` along `hypergeometricReflVec` and `e_d`. -/
theorem leveltOne_eq_transvectionByVec_of_coeff_zero_eq {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0) :
    leveltOne d f g hf hg =
      transvectionByVec (hypergeometricReflVec d f g hf) (Pi.single (Fin.last d) 1)
        (dotProduct_single_last_hypergeometricReflVec_of_coeff_zero_eq hf h0) := by
  ext1
  rw [coe_leveltOne_eq_one_sub_vecMulVec, coe_transvectionByVec]

/-- When `f.coeff 0 = -g.coeff 0`, `Matrix.hypergeometricReflVec` has pairing `2` with the final
coordinate functional `Pi.single (Fin.last d) 1`. -/
theorem dotProduct_single_last_hypergeometricReflVec_of_coeff_zero_eq_neg {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (h0 : f.coeff 0 = -g.coeff 0) :
    Pi.single (Fin.last d) (1 : R) ⬝ᵥ hypergeometricReflVec d f g hf = 2 := by
  have hg0 : g.coeff 0 = -(hf.unit : R) := by
    rw [hf.unit_spec, h0, neg_neg]
  rw [single_dotProduct, one_mul, hypergeometricReflVec_last, hg0, mul_neg, Units.inv_mul]
  ring

/-- Involutive reflection regime: when `f.coeff 0 = -g.coeff 0`, `Matrix.leveltOne` has determinant
`-1`. -/
theorem det_leveltOne_of_coeff_zero_eq_neg {d : ℕ} {f g : R[X]} (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = -g.coeff 0) :
    (leveltOne d f g hf hg : Matrix (Fin (d + 1)) (Fin (d + 1)) R).det = -1 := by
  have hg0 : g.coeff 0 = -(hf.unit : R) := by
    rw [hf.unit_spec, h0, neg_neg]
  rw [det_leveltOne, hg0, mul_neg, Units.inv_mul]

/-- Involutive reflection regime: when `f.coeff 0 = -g.coeff 0`, `Matrix.leveltOne` is an
involution (`leveltOne ^ 2 = 1`) in `GL (Fin (d + 1)) R`. -/
theorem leveltOne_sq_eq_one_of_coeff_zero_eq_neg {d : ℕ} {f g : R[X]} (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = -g.coeff 0) :
    leveltOne d f g hf hg ^ 2 = 1 := by
  ext1
  rw [sq, Units.val_mul, coe_leveltOne_eq_one_sub_vecMulVec,
    TauCeti.one_sub_vecMulVec_mul_self (1 : R)
      ((dotProduct_single_last_hypergeometricReflVec_of_coeff_zero_eq_neg hf h0).trans
        one_add_one_eq_two.symm),
    sub_self, zero_smul, one_smul, zero_add, Units.val_one]

/-- Exact forward pairing in dimension `d + 2` when `f.coeff 0 = g.coeff 0`: the final coordinate
of `companion (d + 2) f *ᵥ hypergeometricReflVec (d + 1) f g hf` equals
`g.coeff (d + 1) - f.coeff (d + 1)`. -/
theorem companion_mulVec_hypergeometricReflVec_last {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (h0 : f.coeff 0 = g.coeff 0) :
    (companion (d + 2) f *ᵥ hypergeometricReflVec (d + 1) f g hf) (Fin.last (d + 1)) =
      g.coeff (d + 1) - f.coeff (d + 1) := by
  rw [← Fin.succ_last d,
    companion_mulVec_succ_of_last_eq_zero f
      (hypergeometricReflVec_last_of_coeff_zero_eq hf h0) (Fin.last d),
    hypergeometricReflVec_castSucc_of_coeff_zero_eq hf h0 (Fin.last d), Fin.val_last]

/-- Exact inverse pairing in dimension `d + 2` when `f.coeff 0 = g.coeff 0`: the final coordinate
of `companionInv (d + 1) f hf.unit *ᵥ hypergeometricReflVec (d + 1) f g hf` equals
`(↑hf.unit⁻¹ : R) * (f.coeff 1 - g.coeff 1)`. -/
theorem companionInv_mulVec_hypergeometricReflVec_last {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (h0 : f.coeff 0 = g.coeff 0) :
    (companionInv (d + 1) f hf.unit *ᵥ hypergeometricReflVec (d + 1) f g hf)
        (Fin.last (d + 1)) =
      (↑hf.unit⁻¹ : R) * (f.coeff 1 - g.coeff 1) := by
  rw [companionInv_mulVec_last, ← Fin.castSucc_zero,
    hypergeometricReflVec_castSucc_of_coeff_zero_eq hf h0 0, Fin.val_zero, zero_add]
  ring

end CommRing

section OrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Hypergeometric transvection ping-pong over a strict linearly ordered commutative ring: in
dimension `d + 2` when `f.coeff 0 = g.coeff 0`, `2 ≤ |g.coeff (d + 1) - f.coeff (d + 1)|`, and
`2 ≤ |(↑hf.unit⁻¹ : R) * (f.coeff 1 - g.coeff 1)|`, the elements `leveltOne (d + 1) f g hf hg` and
`companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹` freely generate a rank-two free subgroup
of `GL (Fin (d + 2)) R`. -/
theorem injective_freeGroup_lift_hypergeometric {d : ℕ} {f g : R[X]} (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    (hd : 2 ≤ |g.coeff (d + 1) - f.coeff (d + 1)|)
    (h1 : 2 ≤ |(↑hf.unit⁻¹ : R) * (f.coeff 1 - g.coeff 1)|) :
    Function.Injective
      (FreeGroup.lift
        ![leveltOne (d + 1) f g hf hg,
          companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹]) := by
  rw [← leveltInfty_mul_leveltOne_mul_leveltInfty_inv,
    leveltOne_eq_transvectionByVec_of_coeff_zero_eq hf hg h0]
  refine injective_freeGroup_lift_transvectionByVec_conj
    (dotProduct_single_last_hypergeometricReflVec_of_coeff_zero_eq hf h0) ?_ ?_
  · rwa [coe_leveltInfty, single_dotProduct, one_mul,
      companion_mulVec_hypergeometricReflVec_last hf h0]
  · rwa [coe_leveltInfty_inv, single_dotProduct, one_mul,
      companionInv_mulVec_hypergeometricReflVec_last hf h0]

/-- Arbitrary-rank conjugate free subgroups in `GL (Fin (d + 2)) R`: for any injective family of
integer exponents `k : ι → ℤ`, conjugating `leveltOne (d + 1) f g hf hg` by the `k i`-th powers of
`companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹` yields a free basis under the
hypergeometric ping-pong hypotheses. -/
theorem injective_freeGroup_lift_conj_hypergeometric {ι : Type*} {k : ι → ℤ}
    (hk : Function.Injective k) {d : ℕ} {f g : R[X]} (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    (hd : 2 ≤ |g.coeff (d + 1) - f.coeff (d + 1)|)
    (h1 : 2 ≤ |(↑hf.unit⁻¹ : R) * (f.coeff 1 - g.coeff 1)|) :
    Function.Injective (FreeGroup.lift fun i ↦
      (companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹) ^ k i *
        leveltOne (d + 1) f g hf hg *
        ((companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹) ^ k i)⁻¹) := by
  simp_rw [← leveltInfty_mul_leveltOne_mul_leveltInfty_inv,
    leveltOne_eq_transvectionByVec_of_coeff_zero_eq hf hg h0]
  refine injective_freeGroup_lift_conj_transvectionByVec_conj hk
    (dotProduct_single_last_hypergeometricReflVec_of_coeff_zero_eq hf h0) ?_ ?_
  · rwa [coe_leveltInfty, single_dotProduct, one_mul,
      companion_mulVec_hypergeometricReflVec_last hf h0]
  · rwa [coe_leveltInfty_inv, single_dotProduct, one_mul,
      companionInv_mulVec_hypergeometricReflVec_last hf h0]

/-- Specialization of `Matrix.injective_freeGroup_lift_hypergeometric` when
`f.coeff 0 = g.coeff 0 ∈ {1, -1}`, `2 ≤ |f.coeff (d + 1) - g.coeff (d + 1)|`, and
`2 ≤ |f.coeff 1 - g.coeff 1|`. -/
theorem injective_freeGroup_lift_hypergeometric_of_coeff_zero_eq_one_or_neg_one {d : ℕ}
    {f g : R[X]} (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0))
    (h0 : f.coeff 0 = g.coeff 0) (hc : f.coeff 0 = 1 ∨ f.coeff 0 = -1)
    (hd : 2 ≤ |f.coeff (d + 1) - g.coeff (d + 1)|)
    (h1 : 2 ≤ |f.coeff 1 - g.coeff 1|) :
    Function.Injective
      (FreeGroup.lift
        ![leveltOne (d + 1) f g hf hg,
          companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹]) := by
  refine injective_freeGroup_lift_hypergeometric hf hg h0 ?_ ?_
  · rwa [abs_sub_comm]
  · rcases hc with hc1 | hcn1
    · have hinv : (↑hf.unit⁻¹ : R) = 1 := by
        have hu : (hf.unit : R) = 1 := hf.unit_spec.trans hc1
        simpa only [hu, mul_one] using Units.inv_mul hf.unit
      rwa [hinv, one_mul]
    · have hinv : (↑hf.unit⁻¹ : R) = -1 := by
        have hu : (hf.unit : R) = -1 := hf.unit_spec.trans hcn1
        have hmul := Units.inv_mul hf.unit
        rw [hu, mul_neg, mul_one, neg_eq_iff_eq_neg] at hmul
        exact hmul
      rwa [hinv, neg_one_mul, abs_neg]

/-- Specialization of `Matrix.injective_freeGroup_lift_hypergeometric` when `f.coeff 0 = 1`,
`g.coeff 0 = 1`, `2 ≤ |f.coeff (d + 1) - g.coeff (d + 1)|`, and `2 ≤ |f.coeff 1 - g.coeff 1|`. -/
theorem injective_freeGroup_lift_hypergeometric_of_coeff_zero_eq_one {d : ℕ} {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0))
    (hf0 : f.coeff 0 = 1) (hg0 : g.coeff 0 = 1)
    (hd : 2 ≤ |f.coeff (d + 1) - g.coeff (d + 1)|)
    (h1 : 2 ≤ |f.coeff 1 - g.coeff 1|) :
    Function.Injective
      (FreeGroup.lift
        ![leveltOne (d + 1) f g hf hg,
          companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹]) :=
  injective_freeGroup_lift_hypergeometric_of_coeff_zero_eq_one_or_neg_one hf hg
    (hf0.trans hg0.symm) (Or.inl hf0) hd h1

/-- Exponential positive-word growth inside `Matrix.hypergeometricGroup`: under the hypergeometric
ping-pong hypotheses in dimension `d + 2`, positive words of length `L` in `leveltOne` and
`companionGL g * (companionGL f)⁻¹` form a subset of cardinality `2 ^ L` inside
`hypergeometricGroup (d + 1) f g hf hg`. -/
theorem natCard_range_boolWord_hypergeometric {d : ℕ} {f g : R[X]} (hf : IsUnit (f.coeff 0))
    (hg : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    (hd : 2 ≤ |g.coeff (d + 1) - f.coeff (d + 1)|)
    (h1 : 2 ≤ |(↑hf.unit⁻¹ : R) * (f.coeff 1 - g.coeff 1)|) (L : ℕ) :
    Nat.card
      (Set.range
        (Subgroup.boolWord
          (leveltOne (d + 1) f g hf hg)
          (companionGL (d + 1) g hg * (companionGL (d + 1) f hf)⁻¹)
          (leveltOne_mem_hypergeometricGroup (d + 1) f g hf hg)
          (companionGL_mul_companionGL_inv_mem_hypergeometricGroup (d + 1) f g hf hg)
          L)) = 2 ^ L :=
  Subgroup.natCard_range_boolWord _ _ (injective_freeGroup_lift_hypergeometric hf hg h0 hd h1) L

end OrderedRing

section QuinticMirror

private lemma quinticMirror_f_eq :
    ((X - 1 : ℤ[X]) ^ 4) = X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1 := by
  ring

private lemma quinticMirror_g_eq :
    Polynomial.cyclotomic 5 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Polynomial.cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]

/-- Quintic mirror fourfold family in `GL (Fin 4) ℤ`: for $f(X) = (X - 1)^4$ and
$g(X) = \Phi_5(X)$, `leveltOne 3 f g` and `companionGL 3 g * (companionGL 3 f)⁻¹` freely generate a
free subgroup of rank two inside `hypergeometricGroup 3 f g`. -/
theorem injective_freeGroup_lift_quinticMirror :
    Function.Injective
      (FreeGroup.lift
        ![leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ)
            (isUnit_X_sub_one_pow_coeff_zero 4) (isUnit_cyclotomic_coeff_zero (by decide)),
          companionGL 3 (Polynomial.cyclotomic 5 ℤ)
              (isUnit_cyclotomic_coeff_zero (by decide)) *
            (companionGL 3 ((X - 1 : ℤ[X]) ^ 4)
              (isUnit_X_sub_one_pow_coeff_zero 4))⁻¹]) := by
  refine injective_freeGroup_lift_hypergeometric_of_coeff_zero_eq_one
    (d := 2) _ _ ?_ ?_ ?_ ?_
  · simp only [quinticMirror_f_eq, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one,
      coeff_ofNat_mul]
    norm_num
  · simp only [quinticMirror_g_eq, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    norm_num
  · simp only [quinticMirror_f_eq, quinticMirror_g_eq, coeff_add, coeff_sub, coeff_X_pow, coeff_X,
      coeff_one, coeff_ofNat_mul]
    norm_num
  · simp only [quinticMirror_f_eq, quinticMirror_g_eq, coeff_add, coeff_sub, coeff_X_pow, coeff_X,
      coeff_one, coeff_ofNat_mul]
    norm_num

/-- Exponential positive-word growth in the quintic mirror hypergeometric monodromy group
$\mathcal{H}_4((X - 1)^4, \Phi_5) \le \mathrm{GL}_4(\mathbb{Z})$: positive words of length `L` have
exact cardinality `2 ^ L`. -/
theorem natCard_range_boolWord_quinticMirror (L : ℕ) :
    Nat.card
      (Set.range
        (Subgroup.boolWord
          (leveltOne 3 ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ)
            (isUnit_X_sub_one_pow_coeff_zero 4) (isUnit_cyclotomic_coeff_zero (by decide)))
          (companionGL 3 (Polynomial.cyclotomic 5 ℤ)
              (isUnit_cyclotomic_coeff_zero (by decide)) *
            (companionGL 3 ((X - 1 : ℤ[X]) ^ 4)
              (isUnit_X_sub_one_pow_coeff_zero 4))⁻¹)
          (leveltOne_mem_hypergeometricGroup 3 ((X - 1 : ℤ[X]) ^ 4)
            (Polynomial.cyclotomic 5 ℤ) (isUnit_X_sub_one_pow_coeff_zero 4)
            (isUnit_cyclotomic_coeff_zero (by decide)))
          (companionGL_mul_companionGL_inv_mem_hypergeometricGroup 3 ((X - 1 : ℤ[X]) ^ 4)
            (Polynomial.cyclotomic 5 ℤ) (isUnit_X_sub_one_pow_coeff_zero 4)
            (isUnit_cyclotomic_coeff_zero (by decide)))
          L)) = 2 ^ L :=
  Subgroup.natCard_range_boolWord _ _ injective_freeGroup_lift_quinticMirror L

/-- In the quintic mirror Levelt triple over `ℤ`, the local monodromy generator
`leveltZero 3 (cyclotomic 5 ℤ)` at $0$ has exact finite multiplicative order `5`. -/
theorem orderOf_leveltZero_quinticMirror :
    orderOf
      (leveltZero 3 (Polynomial.cyclotomic 5 ℤ)
        (isUnit_cyclotomic_coeff_zero (by decide))) = 5 := by
  rw [leveltZero_def, orderOf_inv]
  exact orderOf_companionGL_cyclotomic_five

end QuinticMirror

section EqualPolynomialDegeneracy

variable {R : Type*} [Ring R]

/-- Equal-polynomial degeneracy: when both polynomials coincide, `leveltOne d f f hf hf = 1` in
`GL (Fin (d + 1)) R`. -/
@[simp]
theorem leveltOne_self (d : ℕ) (f : R[X]) (hf : IsUnit (f.coeff 0)) :
    leveltOne d f f hf hf = 1 := by
  rw [leveltOne_def, inv_mul_cancel]

/-- Equal-polynomial negative witness: over any ring `R`, the free-group lift sending the two free
generators to `leveltOne d f f hf hf` and its `leveltInfty d f hf`-conjugate is trivial and not
injective. -/
theorem not_injective_freeGroup_lift_hypergeometric_self (d : ℕ) (f : R[X])
    (hf : IsUnit (f.coeff 0)) :
    ¬ Function.Injective
      (FreeGroup.lift
        ![leveltOne d f f hf hf,
          leveltInfty d f hf * leveltOne d f f hf hf * (leveltInfty d f hf)⁻¹]) := by
  intro hinj
  have heq :
      FreeGroup.lift
          ![leveltOne d f f hf hf,
            leveltInfty d f hf * leveltOne d f f hf hf * (leveltInfty d f hf)⁻¹]
          (FreeGroup.of 0) =
        FreeGroup.lift
          ![leveltOne d f f hf hf,
            leveltInfty d f hf * leveltOne d f f hf hf * (leveltInfty d f hf)⁻¹]
          (FreeGroup.of 1) := by
    simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one, leveltOne_self,
      mul_one, mul_inv_cancel]
  exact Fin.zero_ne_one (FreeGroup.of_injective (hinj heq))

end EqualPolynomialDegeneracy

end PaperLib.Matrix
