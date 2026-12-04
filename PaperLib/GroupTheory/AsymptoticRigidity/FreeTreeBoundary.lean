module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundary
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryMeasure
public import PaperLib.GroupTheory.FreeGroup.CentralTree
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Full-Automorphism and Free-Group Actions on `TreeBoundary X`

Extends the visual-boundary action, Busemann cocycle, and visual-measure Radon--Nikodym formula
from the parity-preserving subgroup `AltTreeGroup X` to arbitrary graph automorphisms
`g : freeCayleyTree X ≃g freeCayleyTree X` and specializes them to the left-translation action of
`FreeGroup X` on `TreeBoundary X`. Also proves `(visualMeasure X).IsOpenPosMeasure` for every
nonempty finite alphabet `X`, and relates the Busemann cocycle and shifted rays to longest common
prefixes of reduced words (`FreeGroup.lcp`).

## Main declarations

- `Group.BurgerMozes.TreeBoundary.isoBusemann`: integer Busemann cocycle for any automorphism
  `g : freeCayleyTree X ≃g freeCayleyTree X`.
- `Group.BurgerMozes.TreeBoundary.isoImgRay`, `Group.BurgerMozes.TreeBoundary.isoSmul`:
  boundary image ray and continuous left action of `freeCayleyTree X ≃g freeCayleyTree X` on
  `TreeBoundary X`, packaged as homeomorphisms `homeomorphIsoSmul`.
- `Group.BurgerMozes.TreeBoundary.isOpenPosMeasure_visualMeasure`: every nonempty open subset of
  `TreeBoundary X` has strictly positive `visualMeasure X` whenever `1 ≤ Fintype.card X`.
- `Group.BurgerMozes.TreeBoundary.isoVisualJac`,
  `Group.BurgerMozes.TreeBoundary.map_isoSmul_visualMeasure`,
  `Group.BurgerMozes.TreeBoundary.rnDeriv_map_isoSmul_visualMeasure`:
  exact Radon--Nikodym derivative of `visualMeasure X` under any tree automorphism.
- `Group.BurgerMozes.TreeBoundary.freeSmul`, `Group.BurgerMozes.TreeBoundary.freeBusemann`,
  `Group.BurgerMozes.TreeBoundary.freeVisualJac`: specialization to `leftTrans γ` (`FreeGroup X`).
- `Group.BurgerMozes.TreeBoundary.toWord_ray`,
  `Group.BurgerMozes.TreeBoundary.freeBusemann_inv_eq_norm_sub_two_mul_lcp`,
  `Group.BurgerMozes.TreeBoundary.lcp_inv_ray_freeSmul_inv`: explicit reduced-word prefix
  formulas for rays, Busemann cocycles, and left-translated rays.
-/

@[expose] public section

open SimpleGraph Topology Filter MeasureTheory
open scoped ENNReal NNReal

namespace Group.BurgerMozes.TreeBoundary

/-! ### 1. Automorphism Busemann Cocycle and Boundary Action -/

section IsoAction

variable {X : Type*} [DecidableEq X]

/-- Along any geodesic ray past `norm (g 1)`, every step increases distance from `1` by `1` and
preserves parent pointers. -/
lemma norm_map_iso_ray_succ (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    {m : ℕ} (hm : FreeGroup.norm (g 1) ≤ m) :
    FreeGroup.norm (g (ray ξ (m + 1))) = FreeGroup.norm (g (ray ξ m)) + 1 ∧
      parent (g (ray ξ (m + 1))) = g (ray ξ m) := by
  let u := g (ray ξ m)
  let w := g (ray ξ (m + 1))
  have hadj : (freeCayleyTree X).Adj u w := g.map_rel_iff.mpr (adj_ray_succ ξ m)
  have hdiff := wordDist_adj_diff_one hadj (1 : FreeGroup X)
  have hdu : wordDist u 1 = FreeGroup.norm u := wordDist_one_right u
  have hdw : wordDist w 1 = FreeGroup.norm w := wordDist_one_right w
  rw [hdu, hdw] at hdiff
  have hinc : FreeGroup.norm w = FreeGroup.norm u + 1 := by
    rcases hdiff with h | h
    · exact h
    · exfalso
      have ha : inBranch u w 1 := by rw [inBranch_iff, hdw, hdu]; omega
      have hb : inBranch w u (g 1) := by
        rw [inBranch_iff]
        have h1 : wordDist u (g 1) = m := by
          rw [wordDist_comm, wordDist_map, wordDist_one_left, norm_ray ξ m]
        have h2 : wordDist w (g 1) = m + 1 := by
          rw [wordDist_comm, wordDist_map, wordDist_one_left, norm_ray ξ (m + 1)]
        omega
      have hsplit := wordDist_eq_of_inBranch hadj ha hb
      have h1g : wordDist (1 : FreeGroup X) (g 1) = FreeGroup.norm (g 1) := wordDist_one_left (g 1)
      have hug : wordDist u (g 1) = m := by
        rw [wordDist_comm, wordDist_map, wordDist_one_left, norm_ray ξ m]
      omega
  exact ⟨hinc, (parent_unique hadj.symm (by omega)).symm⟩

/-- Distance-monotonicity along any geodesic ray shifted past `FreeGroup.norm (g 1)`. -/
lemma norm_map_iso_ray_add (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    {m : ℕ} (hm : FreeGroup.norm (g 1) ≤ m) :
    ∀ k : ℕ, FreeGroup.norm (g (ray ξ (m + k))) = FreeGroup.norm (g (ray ξ m)) + k
  | 0 => by simp
  | k + 1 => by
    have ih := norm_map_iso_ray_add g ξ hm k
    have hstep := (norm_map_iso_ray_succ g ξ (m := m + k) (by omega)).1
    rw [show m + (k + 1) = m + k + 1 by omega, hstep, ih]
    omega

/-- Iterating `parent` `k` times from `g (ray ξ (m + k))` returns `g (ray ξ m)` once
`FreeGroup.norm (g 1) ≤ m`. -/
lemma parent_iter_map_iso_ray (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    {m : ℕ} (hm : FreeGroup.norm (g 1) ≤ m) :
    ∀ k : ℕ, parent^[k] (g (ray ξ (m + k))) = g (ray ξ m)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, show m + (k + 1) = m + k + 1 by omega,
      (norm_map_iso_ray_succ g ξ (m := m + k) (by omega)).2,
      parent_iter_map_iso_ray g ξ hm k]

/-- The Busemann cocycle `isoBusemann g ξ = norm (g (ray ξ m)) - m` (for `m ≥ norm (g 1)`) for an
arbitrary graph automorphism `g : freeCayleyTree X ≃g freeCayleyTree X`. -/
def isoBusemann (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) : ℤ :=
  (FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1)))) : ℤ) - (FreeGroup.norm (g 1) : ℤ)

/-- Definitional unfolding of `isoBusemann`. -/
lemma isoBusemann_def (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    isoBusemann g ξ =
      (FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1)))) : ℤ) - (FreeGroup.norm (g 1) : ℤ) :=
  rfl

/-- Evaluation of `isoBusemann g ξ` along any ray prefix `m ≥ FreeGroup.norm (g 1)`. -/
lemma isoBusemann_eq_sub (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    isoBusemann g ξ = (FreeGroup.norm (g (ray ξ m)) : ℤ) - (m : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [isoBusemann_def, norm_map_iso_ray_add g ξ le_rfl k]
  omega

/-- Triangle lower bound `m ≤ FreeGroup.norm (g (ray ξ m)) + FreeGroup.norm (g 1)`. -/
lemma norm_map_iso_ray_ge_sub (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    (m : ℕ) : m ≤ FreeGroup.norm (g (ray ξ m)) + FreeGroup.norm (g 1) := by
  have htri := wordDist_triangle (g 1) (1 : FreeGroup X) (g (ray ξ m))
  have h1 : wordDist (g 1) (g (ray ξ m)) = m := by
    rw [wordDist_map, wordDist_one_left, norm_ray ξ m]
  have h2 : wordDist (g 1) 1 = FreeGroup.norm (g 1) := wordDist_one_right (g 1)
  have h3 : wordDist (1 : FreeGroup X) (g (ray ξ m)) = FreeGroup.norm (g (ray ξ m)) :=
    wordDist_one_left _
  omega

/-- Triangle upper bound `FreeGroup.norm (g (ray ξ m)) ≤ m + FreeGroup.norm (g 1)`. -/
lemma norm_map_iso_ray_le_add (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    (m : ℕ) : FreeGroup.norm (g (ray ξ m)) ≤ m + FreeGroup.norm (g 1) := by
  have htri := wordDist_triangle (1 : FreeGroup X) (g 1) (g (ray ξ m))
  have h1 : wordDist (1 : FreeGroup X) (g (ray ξ m)) = FreeGroup.norm (g (ray ξ m)) :=
    wordDist_one_left _
  have h2 : wordDist (1 : FreeGroup X) (g 1) = FreeGroup.norm (g 1) := wordDist_one_left (g 1)
  have h3 : wordDist (g 1) (g (ray ξ m)) = m := by
    rw [wordDist_map, wordDist_one_left, norm_ray ξ m]
  omega

/-- Uniform bound `|isoBusemann g ξ| ≤ FreeGroup.norm (g 1)`. -/
lemma abs_isoBusemann_le (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    |isoBusemann g ξ| ≤ (FreeGroup.norm (g 1) : ℤ) := by
  have hlow := norm_map_iso_ray_ge_sub g ξ (FreeGroup.norm (g 1))
  have hhi := norm_map_iso_ray_le_add g ξ (FreeGroup.norm (g 1))
  rw [isoBusemann_def, abs_le]
  omega

/-- The automorphism Busemann cocycle vanishes at the identity automorphism. -/
@[simp] lemma isoBusemann_one (ξ : TreeBoundary X) :
    isoBusemann (1 : freeCayleyTree X ≃g freeCayleyTree X) ξ = 0 := by
  simp [isoBusemann_def]

/-- The `k`-th vertex along the image geodesic ray of `ξ` under
`g : freeCayleyTree X ≃g freeCayleyTree X`. -/
def isoImgRay (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) (k : ℕ) :
    FreeGroup X :=
  parent^[FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1) + k))) - k]
    (g (ray ξ (FreeGroup.norm (g 1) + k)))

/-- Definitional unfolding of `isoImgRay`. -/
lemma isoImgRay_def (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) (k : ℕ) :
    isoImgRay g ξ k =
      parent^[FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1) + k))) - k]
        (g (ray ξ (FreeGroup.norm (g 1) + k))) :=
  rfl

/-- Stabilization formula expressing `isoImgRay g ξ k` from any `m ≥ FreeGroup.norm (g 1)` with
`k ≤ FreeGroup.norm (g (ray ξ m))`. -/
lemma isoImgRay_eq_of_le (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    {k m : ℕ} (hm : FreeGroup.norm (g 1) ≤ m) (hkm : k ≤ FreeGroup.norm (g (ray ξ m))) :
    isoImgRay g ξ k = parent^[FreeGroup.norm (g (ray ξ m)) - k] (g (ray ξ m)) := by
  have hstep : ∀ {m₁ m₂ : ℕ}, FreeGroup.norm (g 1) ≤ m₁ → m₁ ≤ m₂ →
      k ≤ FreeGroup.norm (g (ray ξ m₁)) →
      parent^[FreeGroup.norm (g (ray ξ m₂)) - k] (g (ray ξ m₂)) =
        parent^[FreeGroup.norm (g (ray ξ m₁)) - k] (g (ray ξ m₁)) := by
    intro m₁ m₂ hm₁ hle hk₁
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [norm_map_iso_ray_add g ξ hm₁ d,
      show FreeGroup.norm (g (ray ξ m₁)) + d - k =
        (FreeGroup.norm (g (ray ξ m₁)) - k) + d by omega,
      Function.iterate_add_apply, parent_iter_map_iso_ray g ξ hm₁ d]
  have hk0 : k ≤ FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1) + k))) := by
    have := norm_map_iso_ray_ge_sub g ξ (FreeGroup.norm (g 1) + k); omega
  rw [isoImgRay_def]
  by_cases hle : FreeGroup.norm (g 1) + k ≤ m
  · exact (hstep (by omega) hle hk0).symm
  · exact hstep hm (by omega) hkm

/-- Word length of `isoImgRay g ξ k` equals `k`. -/
lemma norm_isoImgRay (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) (k : ℕ) :
    FreeGroup.norm (isoImgRay g ξ k) = k := by
  have hk0 : k ≤ FreeGroup.norm (g (ray ξ (FreeGroup.norm (g 1) + k))) := by
    have := norm_map_iso_ray_ge_sub g ξ (FreeGroup.norm (g 1) + k); omega
  rw [isoImgRay_def, norm_parent_iter (by omega)]
  omega

/-- The `0`-th vertex of `isoImgRay g ξ` is the group identity `1`. -/
@[simp] lemma isoImgRay_zero (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    isoImgRay g ξ 0 = 1 :=
  FreeGroup.norm_eq_zero.mp (norm_isoImgRay g ξ 0)

/-- Every nontrivial image-ray vertex `isoImgRay g ξ (k + 1)` differs from `1`. -/
lemma isoImgRay_succ_ne_one (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    (k : ℕ) : isoImgRay g ξ (k + 1) ≠ 1 := by
  intro h
  have hn := norm_isoImgRay g ξ (k + 1)
  rw [h, FreeGroup.norm_one] at hn
  omega

/-- Rootward parent compatibility `parent (isoImgRay g ξ (k + 1)) = isoImgRay g ξ k`. -/
lemma parent_isoImgRay_succ (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    (k : ℕ) : parent (isoImgRay g ξ (k + 1)) = isoImgRay g ξ k := by
  let m := FreeGroup.norm (g 1) + (k + 1)
  have hm : FreeGroup.norm (g 1) ≤ m := by omega
  have hkm : k + 1 ≤ FreeGroup.norm (g (ray ξ m)) := by
    have := norm_map_iso_ray_ge_sub g ξ m; omega
  rw [isoImgRay_eq_of_le g ξ hm hkm, isoImgRay_eq_of_le g ξ hm (by omega),
    show FreeGroup.norm (g (ray ξ m)) - k =
      (FreeGroup.norm (g (ray ξ m)) - (k + 1)) + 1 by omega, Function.iterate_succ_apply']

/-- At `k = FreeGroup.norm (g (ray ξ m))` with `FreeGroup.norm (g 1) ≤ m`, `isoImgRay` equals
`g (ray ξ m)`. -/
lemma isoImgRay_eq_map_ray (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X)
    {m : ℕ} (hm : FreeGroup.norm (g 1) ≤ m) :
    isoImgRay g ξ (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m) := by
  rw [isoImgRay_eq_of_le g ξ hm le_rfl, Nat.sub_self, Function.iterate_zero_apply]

/-- Action of an arbitrary graph automorphism `g : freeCayleyTree X ≃g freeCayleyTree X` on a
boundary ray `ξ : TreeBoundary X`. -/
def isoSmul (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) : TreeBoundary X where
  seq k := invLetter (parentStep (isoImgRay g ξ (k + 1)) (isoImgRay_succ_ne_one g ξ k))
  reduced n := by
    intro heq
    have hinv : parentStep (isoImgRay g ξ (n + 2)) (isoImgRay_succ_ne_one g ξ (n + 1)) =
        invLetter (parentStep (isoImgRay g ξ (n + 1)) (isoImgRay_succ_ne_one g ξ n)) := by
      simpa using congrArg invLetter heq
    have hmul := parent_mul_inv_parentStep (isoImgRay_succ_ne_one g ξ (n + 1))
    rw [parent_isoImgRay_succ, hinv, invLetter_invLetter] at hmul
    have hpar := parent_of_ne_one (isoImgRay_succ_ne_one g ξ n)
    rw [← hpar] at hmul
    have hnorm := norm_isoImgRay g ξ (n + 2)
    rw [← hmul, parent_isoImgRay_succ, norm_isoImgRay] at hnorm
    omega

/-- The `k`-th ray vertex of `isoSmul g ξ` equals `isoImgRay g ξ k`. -/
lemma ray_isoSmul (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    ∀ k : ℕ, ray (isoSmul g ξ) k = isoImgRay g ξ k
  | 0 => by rw [ray_zero, isoImgRay_zero]
  | k + 1 => by
    rw [ray_succ, ray_isoSmul g ξ k, ← parent_isoImgRay_succ g ξ k]
    exact parent_mul_inv_parentStep (isoImgRay_succ_ne_one g ξ k)

/-- Tail alignment of the translated ray `isoSmul g ξ` with `g (ray ξ m)` for
`FreeGroup.norm (g 1) ≤ m`. -/
lemma ray_isoSmul_map_ray (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm (g 1) ≤ m) :
    ray (isoSmul g ξ) (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m) := by
  rw [ray_isoSmul, isoImgRay_eq_map_ray g ξ hm]

/-- Uniqueness criterion characterizing `isoSmul g ξ` by eventual alignment with `g (ray ξ m)`. -/
lemma eq_isoSmul_of_eventually {g : freeCayleyTree X ≃g freeCayleyTree X} {ξ η : TreeBoundary X}
    {M : ℕ} (hM : ∀ m ≥ M, ray η (FreeGroup.norm (g (ray ξ m))) = g (ray ξ m)) :
    η = isoSmul g ξ := by
  apply ext_of_ray
  intro k
  let m := max M (FreeGroup.norm (g 1)) + FreeGroup.norm (g 1) + k
  have hmM : M ≤ m := by omega
  have hmD : FreeGroup.norm (g 1) ≤ m := by omega
  have hkm : k ≤ FreeGroup.norm (g (ray ξ m)) := by
    have := norm_map_iso_ray_ge_sub g ξ m; omega
  rw [ray_isoSmul, isoImgRay_eq_of_le g ξ hmD hkm, ← hM m hmM, norm_ray]
  have h := parent_iter_ray η (FreeGroup.norm (g (ray ξ m)) - k) k
  rw [show k + (FreeGroup.norm (g (ray ξ m)) - k) = FreeGroup.norm (g (ray ξ m)) by omega] at h
  exact h.symm

/-- The identity graph automorphism acts trivially on `TreeBoundary X`. -/
@[simp] lemma isoSmul_one (ξ : TreeBoundary X) :
    isoSmul (1 : freeCayleyTree X ≃g freeCayleyTree X) ξ = ξ := by
  apply ext_of_ray
  intro k
  rw [ray_isoSmul]
  have h := isoImgRay_eq_map_ray (1 : freeCayleyTree X ≃g freeCayleyTree X) ξ (m := k) (by simp)
  simpa [norm_ray] using h

/-- Multiplicativity of the boundary action: `isoSmul (g₁ * g₂) ξ = isoSmul g₁ (isoSmul g₂ ξ)`. -/
lemma isoSmul_mul (g₁ g₂ : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    isoSmul (g₁ * g₂) ξ = isoSmul g₁ (isoSmul g₂ ξ) := by
  symm
  refine eq_isoSmul_of_eventually (M := FreeGroup.norm (g₁ 1) + FreeGroup.norm (g₂ 1) +
    FreeGroup.norm ((g₁ * g₂) 1)) fun m hm ↦ ?_
  have hm₂ : FreeGroup.norm (g₂ 1) ≤ m := by omega
  let n := FreeGroup.norm (g₂ (ray ξ m))
  have hn₁ : FreeGroup.norm (g₁ 1) ≤ n := by
    have := norm_map_iso_ray_ge_sub g₂ ξ m; omega
  have h2 : ray (isoSmul g₂ ξ) n = g₂ (ray ξ m) := ray_isoSmul_map_ray g₂ ξ hm₂
  have h1 := ray_isoSmul_map_ray g₁ (isoSmul g₂ ξ) hn₁
  rw [h2] at h1
  exact h1

/-- `isoSmul g` and `isoSmul g⁻¹` cancel on the right. -/
@[simp] lemma isoSmul_inv_smul (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    isoSmul g (isoSmul g⁻¹ ξ) = ξ := by
  rw [← isoSmul_mul, mul_inv_cancel, isoSmul_one]

/-- `isoSmul g⁻¹` and `isoSmul g` cancel on the left. -/
@[simp] lemma inv_isoSmul_smul (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    isoSmul g⁻¹ (isoSmul g ξ) = ξ := by
  rw [← isoSmul_mul, inv_mul_cancel, isoSmul_one]

/-- Cocycle identity `isoBusemann (g₁ * g₂) ξ = isoBusemann g₁ (isoSmul g₂ ξ) + isoBusemann g₂ ξ`.
-/
lemma isoBusemann_mul (g₁ g₂ : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    isoBusemann (g₁ * g₂) ξ = isoBusemann g₁ (isoSmul g₂ ξ) + isoBusemann g₂ ξ := by
  let m := FreeGroup.norm (g₁ 1) + FreeGroup.norm (g₂ 1) + FreeGroup.norm ((g₁ * g₂) 1)
  have hm₂ : FreeGroup.norm (g₂ 1) ≤ m := by omega
  have hm₁₂ : FreeGroup.norm ((g₁ * g₂) 1) ≤ m := by omega
  let n := FreeGroup.norm (g₂ (ray ξ m))
  have hn₁ : FreeGroup.norm (g₁ 1) ≤ n := by
    have := norm_map_iso_ray_ge_sub g₂ ξ m; omega
  rw [isoBusemann_eq_sub (g₁ * g₂) ξ hm₁₂, isoBusemann_eq_sub g₂ ξ hm₂,
    isoBusemann_eq_sub g₁ (isoSmul g₂ ξ) hn₁]
  have h2 : ray (isoSmul g₂ ξ) n = g₂ (ray ξ m) := ray_isoSmul_map_ray g₂ ξ hm₂
  rw [h2]
  change ((FreeGroup.norm (g₁ (g₂ (ray ξ m))) : ℤ) - m) =
    ((FreeGroup.norm (g₁ (g₂ (ray ξ m))) : ℤ) - n) + ((n : ℤ) - m)
  omega

/-- Inverse cocycle identity `isoBusemann g⁻¹ (isoSmul g ξ) = -isoBusemann g ξ`. -/
lemma isoBusemann_inv (g : freeCayleyTree X ≃g freeCayleyTree X) (ξ : TreeBoundary X) :
    isoBusemann g⁻¹ (isoSmul g ξ) = -isoBusemann g ξ := by
  have h := isoBusemann_mul g⁻¹ g ξ
  rw [inv_mul_cancel, isoBusemann_one] at h
  omega

/-- Cylinder transport `ξ ∈ cyl u → isoSmul g ξ ∈ cyl (g u)` whenever `norm (g 1) ≤ norm u`. -/
lemma isoSmul_mem_cyl_of_le (g : freeCayleyTree X ≃g freeCayleyTree X) {u : FreeGroup X}
    (hu : FreeGroup.norm (g 1) ≤ FreeGroup.norm u) {ξ : TreeBoundary X} (hξ : ξ ∈ cyl u) :
    isoSmul g ξ ∈ cyl (g u) := by
  rw [mem_cyl_iff] at hξ ⊢
  have h := ray_isoSmul_map_ray g ξ hu
  rwa [hξ] at h

/-- Root-displacement symmetry `FreeGroup.norm (g⁻¹ 1) = FreeGroup.norm (g 1)`. -/
lemma norm_inv_iso_one (g : freeCayleyTree X ≃g freeCayleyTree X) :
    FreeGroup.norm (g⁻¹ 1) = FreeGroup.norm (g 1) := by
  have h : wordDist (1 : FreeGroup X) (g⁻¹ 1) = wordDist (g 1) 1 := by
    have := wordDist_map g 1 (g⁻¹ 1)
    rw [show g (g⁻¹ 1) = 1 from g.apply_symm_apply 1] at this
    exact this.symm
  rw [wordDist_one_left, wordDist_one_right] at h
  exact h

/-- Preimage of deep cylinders under `isoSmul g`: `isoSmul g ⁻¹' cyl (g u) = cyl u` when
`2 * FreeGroup.norm (g 1) ≤ FreeGroup.norm u`. -/
lemma isoSmul_preimage_cyl_eq (g : freeCayleyTree X ≃g freeCayleyTree X) {u : FreeGroup X}
    (hu : 2 * FreeGroup.norm (g 1) ≤ FreeGroup.norm u) :
    isoSmul g ⁻¹' cyl (g u) = cyl u := by
  ext ξ
  simp only [Set.mem_preimage]
  constructor
  · intro hη
    have hnorm_gu : FreeGroup.norm (g⁻¹ 1) ≤ FreeGroup.norm (g u) := by
      have htri := wordDist_triangle (g 1) (1 : FreeGroup X) (g u)
      have h1 : wordDist (g 1) (g u) = FreeGroup.norm u := by
        rw [wordDist_map, wordDist_one_left]
      have h2 : wordDist (g 1) 1 = FreeGroup.norm (g 1) := wordDist_one_right (g 1)
      have h3 : wordDist (1 : FreeGroup X) (g u) = FreeGroup.norm (g u) := wordDist_one_left (g u)
      rw [norm_inv_iso_one]
      omega
    have hback := isoSmul_mem_cyl_of_le g⁻¹ hnorm_gu hη
    rw [inv_isoSmul_smul, show g⁻¹ (g u) = u from g.symm_apply_apply u] at hback
    exact hback
  · exact isoSmul_mem_cyl_of_le g (by omega)

/-- Image of deep cylinders under `isoSmul g`: `isoSmul g '' cyl u = cyl (g u)` when
`2 * FreeGroup.norm (g 1) ≤ FreeGroup.norm u`. -/
lemma isoSmul_image_cyl_eq (g : freeCayleyTree X ≃g freeCayleyTree X) {u : FreeGroup X}
    (hu : 2 * FreeGroup.norm (g 1) ≤ FreeGroup.norm u) :
    isoSmul g '' cyl u = cyl (g u) := by
  rw [← isoSmul_preimage_cyl_eq g hu, Set.image_preimage_eq]
  intro η
  exact ⟨isoSmul g⁻¹ η, isoSmul_inv_smul g η⟩

/-- Continuity of the boundary automorphism action `isoSmul g`. -/
lemma continuous_isoSmul (g : freeCayleyTree X ≃g freeCayleyTree X) :
    Continuous (isoSmul g) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  obtain ⟨k, hk⟩ := mem_nhds_iff_exists_cyl.mp hs
  let m := FreeGroup.norm (g 1) + k
  refine Filter.mem_of_superset ((isOpen_cyl (ray ξ₀ m)).mem_nhds (cyl_ray_mem ξ₀ m)) ?_
  intro ξ hξ
  apply hk
  rw [mem_cyl_iff, norm_ray, ray_isoSmul, ray_isoSmul, isoImgRay_def, isoImgRay_def]
  have hray : ray ξ m = ray ξ₀ m := by rw [mem_cyl_iff, norm_ray] at hξ; exact hξ
  rw [show FreeGroup.norm (g 1) + k = m from rfl, hray]

/-- Homeomorphism of `TreeBoundary X` induced by a tree automorphism
`g : freeCayleyTree X ≃g freeCayleyTree X`. -/
def homeomorphIsoSmul (g : freeCayleyTree X ≃g freeCayleyTree X) :
    TreeBoundary X ≃ₜ TreeBoundary X where
  toFun := isoSmul g
  invFun := isoSmul g⁻¹
  left_inv := inv_isoSmul_smul g
  right_inv := isoSmul_inv_smul g
  continuous_toFun := continuous_isoSmul g
  continuous_invFun := continuous_isoSmul g⁻¹

/-- Pointwise evaluation of `homeomorphIsoSmul`. -/
@[simp] lemma homeomorphIsoSmul_apply (g : freeCayleyTree X ≃g freeCayleyTree X)
    (ξ : TreeBoundary X) : homeomorphIsoSmul g ξ = isoSmul g ξ := rfl

/-- Pointwise evaluation of `(homeomorphIsoSmul g).symm`. -/
@[simp] lemma homeomorphIsoSmul_symm_apply (g : freeCayleyTree X ≃g freeCayleyTree X)
    (ξ : TreeBoundary X) : (homeomorphIsoSmul g).symm ξ = isoSmul g⁻¹ ξ := rfl

end IsoAction

/-! ### 2. Visual Measure Positivity and Automorphism Radon--Nikodym Derivative -/

section IsoVisualMeasure

/-- Every nonempty open subset of `TreeBoundary X` has strictly positive visual measure whenever
`1 ≤ Fintype.card X`. -/
lemma isOpenPosMeasure_visualMeasure {X : Type*} [Fintype X] (hX : 1 ≤ Fintype.card X) :
    (visualMeasure X).IsOpenPosMeasure := by
  classical
  refine ⟨fun U hU_open hU_ne ↦ ?_⟩
  obtain ⟨ξ, hξU⟩ := hU_ne
  obtain ⟨n, hn⟩ := mem_nhds_iff_exists_cyl.mp (hU_open.mem_nhds hξU)
  have hsub : cyl (ray ξ (n + 1)) ⊆ U :=
    (cyl_subset_of_parent_iter (k := 1) (by rw [norm_ray, norm_ray])
      (by simp [parent_ray_succ ξ n])).trans hn
  have hpos : 0 < visualMeasure X (cyl (ray ξ (n + 1))) := by
    rw [visualMeasure_cyl hX (ray_succ_ne_one ξ n), norm_ray]
    have h2X : ((2 * Fintype.card X : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hq : ((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr h2X)
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hq))
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- Every nonempty finite alphabet yields an open-positive visual measure on `TreeBoundary X`. -/
instance instIsOpenPosMeasureVisualMeasure {X : Type*} [Fintype X] [Nonempty X] :
    (visualMeasure X).IsOpenPosMeasure :=
  isOpenPosMeasure_visualMeasure Fintype.card_pos

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Exact Radon--Nikodym derivative of `Measure.map (isoSmul g) (visualMeasure X)` with respect to
`visualMeasure X`: `q ^ (-isoBusemann g⁻¹ η)` where `q = 2 |X| - 1`. -/
noncomputable def isoVisualJac (g : freeCayleyTree X ≃g freeCayleyTree X) (η : TreeBoundary X) :
    ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (-isoBusemann g⁻¹ η))

/-- Definitional unfolding of `isoVisualJac`. -/
lemma isoVisualJac_def (g : freeCayleyTree X ≃g freeCayleyTree X) (η : TreeBoundary X) :
    isoVisualJac g η =
      ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (-isoBusemann g⁻¹ η)) := rfl

omit [Fintype X] in
/-- Local constancy of the automorphism Busemann cocycle `isoBusemann g`. -/
lemma isLocallyConstant_isoBusemann (g : freeCayleyTree X ≃g freeCayleyTree X) :
    IsLocallyConstant (isoBusemann g) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro η
  let D := FreeGroup.norm (g 1)
  refine Filter.mem_of_superset ((isOpen_cyl (ray η D)).mem_nhds (cyl_ray_mem η D)) fun ξ hξ ↦ ?_
  have hray : ray ξ D = ray η D := by rw [mem_cyl_iff, norm_ray] at hξ; exact hξ
  change isoBusemann g ξ = isoBusemann g η
  rw [isoBusemann_eq_sub g ξ (m := D) le_rfl, isoBusemann_eq_sub g η (m := D) le_rfl, hray]

/-- Local constancy of the automorphism Radon--Nikodym derivative `isoVisualJac g`. -/
lemma isLocallyConstant_isoVisualJac (g : freeCayleyTree X ≃g freeCayleyTree X) :
    IsLocallyConstant (isoVisualJac g) :=
  (isLocallyConstant_isoBusemann g⁻¹).comp fun k ↦
    ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (-k))

/-- Borel measurability of `isoVisualJac g`. -/
lemma measurable_isoVisualJac (g : freeCayleyTree X ≃g freeCayleyTree X) :
    Measurable (isoVisualJac g) :=
  (isLocallyConstant_isoVisualJac g).continuous.measurable

/-- Strict positivity of `isoVisualJac g η` whenever `1 ≤ Fintype.card X`. -/
lemma isoVisualJac_pos (hX : 1 ≤ Fintype.card X) (g : freeCayleyTree X ≃g freeCayleyTree X)
    (η : TreeBoundary X) : 0 < isoVisualJac g η := by
  rw [isoVisualJac_def, ENNReal.ofReal_pos]
  exact zpow_pos (by exact_mod_cast (by omega : 0 < 2 * Fintype.card X - 1)) _

/-- Finiteness of `isoVisualJac g η` in `ℝ≥0∞`. -/
lemma isoVisualJac_ne_top (g : freeCayleyTree X ≃g freeCayleyTree X) (η : TreeBoundary X) :
    isoVisualJac g η ≠ ∞ := ENNReal.ofReal_ne_top

/-- Uniform upper bound `isoVisualJac g η ≤ (2 |X| - 1) ^ norm (g 1)`. -/
lemma isoVisualJac_le (hX : 1 ≤ Fintype.card X) (g : freeCayleyTree X ≃g freeCayleyTree X)
    (η : TreeBoundary X) :
    isoVisualJac g η ≤
      ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (FreeGroup.norm (g 1))) := by
  rw [isoVisualJac_def]
  apply ENNReal.ofReal_le_ofReal
  have hq1 : (1 : ℝ) ≤ ((2 * Fintype.card X - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card X - 1)
  have habs := abs_isoBusemann_le g⁻¹ η
  rw [norm_inv_iso_one, abs_le] at habs
  have hle : -isoBusemann g⁻¹ η ≤ (FreeGroup.norm (g 1) : ℤ) := by omega
  simpa using zpow_le_zpow_right₀ hq1 hle

private lemma ofReal_zpow_mul_inv_pow {q : ℕ} (hq : 0 < q) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ENNReal.ofReal ((q : ℝ) ^ ((b : ℤ) - (a : ℤ))) * (((q : ℝ≥0∞)⁻¹) ^ (b - 1)) =
      ((q : ℝ≥0∞)⁻¹) ^ (a - 1) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hinv_eq : ∀ n : ℕ,
      ((q : ℝ≥0∞)⁻¹) ^ n = ENNReal.ofReal (((q : ℝ) ^ (-(n : ℤ)))) := fun n ↦ by
    rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hqr n),
      ENNReal.ofReal_pow (le_of_lt hqr), ENNReal.ofReal_natCast, ENNReal.inv_pow]
  rw [hinv_eq (b - 1), hinv_eq (a - 1), ← ENNReal.ofReal_mul (le_of_lt (zpow_pos hqr _)),
    ← zpow_add₀ (ne_of_gt hqr)]
  congr 2
  omega

/-- Pushforward of `visualMeasure X` under any tree automorphism
`g : freeCayleyTree X ≃g freeCayleyTree X` equals `(visualMeasure X).withDensity (isoVisualJac g)`.
-/
theorem map_isoSmul_visualMeasure (hX : 1 ≤ Fintype.card X)
    (g : freeCayleyTree X ≃g freeCayleyTree X) :
    Measure.map (isoSmul g) (visualMeasure X) = (visualMeasure X).withDensity (isoVisualJac g) := by
  have _ := isProbabilityMeasure_visualMeasure hX
  have hcont : Continuous (isoSmul g) := continuous_isoSmul g
  have hagree_deep : ∀ v : FreeGroup X, 2 * FreeGroup.norm (g 1) + 1 ≤ FreeGroup.norm v →
      (Measure.map (isoSmul g) (visualMeasure X)) (cyl v) =
        ((visualMeasure X).withDensity (isoVisualJac g)) (cyl v) := by
    intro v hv
    let u := g⁻¹ v
    have hgu : g u = v := g.apply_symm_apply v
    have hv_ne : v ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hv; omega
    have hu_norm : FreeGroup.norm (g 1) + 1 ≤ FreeGroup.norm u := by
      have htri := wordDist_triangle (g⁻¹ 1) (1 : FreeGroup X) (g⁻¹ v)
      have h1 : wordDist (g⁻¹ 1) (g⁻¹ v) = FreeGroup.norm v := by
        rw [wordDist_map, wordDist_one_left]
      have h2 : wordDist (g⁻¹ 1) 1 = FreeGroup.norm (g 1) := by
        rw [wordDist_one_right, norm_inv_iso_one]
      have h3 : wordDist (1 : FreeGroup X) (g⁻¹ v) = FreeGroup.norm u := wordDist_one_left u
      omega
    have hu_ne : u ≠ 1 := by intro h; rw [h, FreeGroup.norm_one] at hu_norm; omega
    have hpre : isoSmul g ⁻¹' cyl v = cyl u := by
      ext ξ
      simp only [Set.mem_preimage]
      constructor
      · intro h
        have := isoSmul_mem_cyl_of_le g⁻¹ (u := v) (by rw [norm_inv_iso_one]; omega) h
        rwa [inv_isoSmul_smul] at this
      · intro h
        have := isoSmul_mem_cyl_of_le g (u := u) (by omega) h
        rwa [hgu] at this
    rw [Measure.map_apply hcont.measurable (measurableSet_cyl v), hpre,
      withDensity_apply _ (measurableSet_cyl v)]
    have hconst : ∀ η ∈ cyl v,
        isoVisualJac g η =
          ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^
            ((FreeGroup.norm v : ℤ) - (FreeGroup.norm u : ℤ))) := by
      intro η hη
      have hb : isoBusemann g⁻¹ η = (FreeGroup.norm u : ℤ) - (FreeGroup.norm v : ℤ) := by
        rw [isoBusemann_eq_sub g⁻¹ η (m := FreeGroup.norm v) (by rw [norm_inv_iso_one]; omega),
          mem_cyl_iff.mp hη]
      rw [isoVisualJac_def, hb]
      congr 2
      omega
    rw [setLIntegral_congr_fun (measurableSet_cyl v) hconst, setLIntegral_const,
      visualMeasure_cyl hX hu_ne, visualMeasure_cyl hX hv_ne, ← mul_assoc,
      mul_comm (ENNReal.ofReal _) ((2 * Fintype.card X : ℕ) : ℝ≥0∞)⁻¹, mul_assoc]
    congr 1
    exact (ofReal_zpow_mul_inv_pow (q := 2 * Fintype.card X - 1) (by omega)
      (a := FreeGroup.norm u) (b := FreeGroup.norm v) (by omega) (by omega)).symm
  have hagree_all : ∀ w : FreeGroup X,
      (Measure.map (isoSmul g) (visualMeasure X)) (cyl w) =
        ((visualMeasure X).withDensity (isoVisualJac g)) (cyl w) := by
    intro w
    let r := max (FreeGroup.norm w) (2 * FreeGroup.norm (g 1) + 1)
    let S := (sphere X r).filter (fun v ↦ parent^[r - FreeGroup.norm w] v = w)
    have hcov : cyl w = ⋃ v ∈ S, cyl v := cyl_eq_biUnion_sphere w (le_max_left _ _)
    have hdisj : (S : Set (FreeGroup X)).PairwiseDisjoint cyl := by
      intro v₁ hv₁ v₂ hv₂ hne
      have h1 : FreeGroup.norm v₁ = r := mem_sphere_iff.mp (Finset.mem_filter.mp hv₁).1
      have h2 : FreeGroup.norm v₂ = r := mem_sphere_iff.mp (Finset.mem_filter.mp hv₂).1
      exact cyl_disjoint_of_norm_eq (h1.trans h2.symm) hne
    rw [hcov, measure_biUnion_finset hdisj (fun v _ ↦ measurableSet_cyl v),
      measure_biUnion_finset hdisj (fun v _ ↦ measurableSet_cyl v)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hnv : FreeGroup.norm v = r := mem_sphere_iff.mp (Finset.mem_filter.mp hv).1
    exact hagree_deep v (by omega)
  have _ : IsProbabilityMeasure (Measure.map (isoSmul g) (visualMeasure X)) :=
    ⟨by rw [Measure.map_apply hcont.measurable .univ, Set.preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (Set.range (cyl (X := X))) borel_eq_generateFrom_cyl
    isPiSystem_cyl ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact hagree_all w
  · simpa [cyl_one] using hagree_all 1

/-- Quasi-measure-preservation of `visualMeasure X` under any tree automorphism `isoSmul g`. -/
lemma quasiMeasurePreserving_isoSmul (hX : 1 ≤ Fintype.card X)
    (g : freeCayleyTree X ≃g freeCayleyTree X) :
    QuasiMeasurePreserving (isoSmul g) (visualMeasure X) (visualMeasure X) := by
  refine ⟨(continuous_isoSmul g).measurable.aemeasurable, ?_⟩
  rw [map_isoSmul_visualMeasure hX g]
  exact withDensity_absolutelyContinuous _ _

/-- Almost-everywhere Radon--Nikodym derivative of `Measure.map (isoSmul g) (visualMeasure X)`
with respect to `visualMeasure X`. -/
theorem rnDeriv_map_isoSmul_visualMeasure (hX : 1 ≤ Fintype.card X)
    (g : freeCayleyTree X ≃g freeCayleyTree X) :
    (Measure.map (isoSmul g) (visualMeasure X)).rnDeriv (visualMeasure X) =ᵐ[visualMeasure X]
      isoVisualJac g := by
  have _ := isProbabilityMeasure_visualMeasure hX
  rw [map_isoSmul_visualMeasure hX g]
  exact Measure.rnDeriv_withDensity (visualMeasure X) (measurable_isoVisualJac g)

end IsoVisualMeasure

/-! ### 3. Left Translation of `FreeGroup X` on `TreeBoundary X` and `lcp` Identities -/

section FreeGroupBoundaryAction

variable {X : Type*} [DecidableEq X]

/-- Left translation action of `γ : FreeGroup X` on `TreeBoundary X`, induced by `leftTrans γ`. -/
def freeSmul (γ : FreeGroup X) (ξ : TreeBoundary X) : TreeBoundary X :=
  isoSmul (leftTrans γ) ξ

/-- Busemann cocycle of `γ : FreeGroup X` on `TreeBoundary X`, induced by `leftTrans γ`. -/
def freeBusemann (γ : FreeGroup X) (ξ : TreeBoundary X) : ℤ :=
  isoBusemann (leftTrans γ) ξ

/-- Definitional unfolding of `freeSmul`. -/
lemma freeSmul_def (γ : FreeGroup X) (ξ : TreeBoundary X) :
    freeSmul γ ξ = isoSmul (leftTrans γ) ξ := rfl

/-- Definitional unfolding of `freeBusemann`. -/
lemma freeBusemann_def (γ : FreeGroup X) (ξ : TreeBoundary X) :
    freeBusemann γ ξ = isoBusemann (leftTrans γ) ξ := rfl

/-- Left translation by `1 : FreeGroup X` acts trivially on `TreeBoundary X`. -/
@[simp] lemma freeSmul_one (ξ : TreeBoundary X) : freeSmul (1 : FreeGroup X) ξ = ξ := by
  rw [freeSmul_def, leftTrans_one, isoSmul_one]

/-- Associativity of the left-translation action `freeSmul`. -/
lemma freeSmul_mul (γ₁ γ₂ : FreeGroup X) (ξ : TreeBoundary X) :
    freeSmul (γ₁ * γ₂) ξ = freeSmul γ₁ (freeSmul γ₂ ξ) := by
  rw [freeSmul_def, leftTrans_mul, isoSmul_mul, ← freeSmul_def, ← freeSmul_def]

/-- `freeSmul γ` and `freeSmul γ⁻¹` cancel on the right. -/
@[simp] lemma freeSmul_inv_smul (γ : FreeGroup X) (ξ : TreeBoundary X) :
    freeSmul γ (freeSmul γ⁻¹ ξ) = ξ := by
  rw [← freeSmul_mul, mul_inv_cancel, freeSmul_one]

/-- `freeSmul γ⁻¹` and `freeSmul γ` cancel on the left. -/
@[simp] lemma inv_freeSmul_smul (γ : FreeGroup X) (ξ : TreeBoundary X) :
    freeSmul γ⁻¹ (freeSmul γ ξ) = ξ := by
  rw [← freeSmul_mul, inv_mul_cancel, freeSmul_one]

/-- Continuity of left translation `freeSmul γ` on `TreeBoundary X`. -/
lemma continuous_freeSmul (γ : FreeGroup X) : Continuous (freeSmul γ) :=
  continuous_isoSmul (leftTrans γ)

/-- Homeomorphism of `TreeBoundary X` induced by left multiplication by `γ : FreeGroup X`. -/
def homeomorphFreeSmul (γ : FreeGroup X) : TreeBoundary X ≃ₜ TreeBoundary X where
  toFun := freeSmul γ
  invFun := freeSmul γ⁻¹
  left_inv := inv_freeSmul_smul γ
  right_inv := freeSmul_inv_smul γ
  continuous_toFun := continuous_freeSmul γ
  continuous_invFun := continuous_freeSmul γ⁻¹

/-- Pointwise evaluation of `homeomorphFreeSmul`. -/
@[simp] lemma homeomorphFreeSmul_apply (γ : FreeGroup X) (ξ : TreeBoundary X) :
    homeomorphFreeSmul γ ξ = freeSmul γ ξ := rfl

/-- Pointwise evaluation of `(homeomorphFreeSmul γ).symm`. -/
@[simp] lemma homeomorphFreeSmul_symm_apply (γ : FreeGroup X) (ξ : TreeBoundary X) :
    (homeomorphFreeSmul γ).symm ξ = freeSmul γ⁻¹ ξ := rfl

/-- The free-group Busemann cocycle vanishes at `1 : FreeGroup X`. -/
@[simp] lemma freeBusemann_one (ξ : TreeBoundary X) : freeBusemann (1 : FreeGroup X) ξ = 0 := by
  rw [freeBusemann_def, leftTrans_one, isoBusemann_one]

/-- Cocycle identity for `freeBusemann` under multiplication. -/
lemma freeBusemann_mul (γ₁ γ₂ : FreeGroup X) (ξ : TreeBoundary X) :
    freeBusemann (γ₁ * γ₂) ξ = freeBusemann γ₁ (freeSmul γ₂ ξ) + freeBusemann γ₂ ξ := by
  rw [freeBusemann_def, leftTrans_mul, isoBusemann_mul, ← freeSmul_def, ← freeBusemann_def,
    ← freeBusemann_def]

/-- Inverse cocycle identity `freeBusemann γ⁻¹ (freeSmul γ ξ) = -freeBusemann γ ξ`. -/
lemma freeBusemann_inv (γ : FreeGroup X) (ξ : TreeBoundary X) :
    freeBusemann γ⁻¹ (freeSmul γ ξ) = -freeBusemann γ ξ := by
  rw [freeBusemann_def, freeBusemann_def, freeSmul_def, leftTrans_inv, isoBusemann_inv]

/-- Evaluation of `freeBusemann γ ξ` along any ray prefix `m ≥ FreeGroup.norm γ`. -/
lemma freeBusemann_eq_sub (γ : FreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm γ ≤ m) :
    freeBusemann γ ξ = (FreeGroup.norm (γ * ray ξ m) : ℤ) - (m : ℤ) := by
  have hm' : FreeGroup.norm (leftTrans γ 1) ≤ m := by
    simpa [leftTrans_apply, mul_one] using hm
  simpa [freeBusemann_def, leftTrans_apply] using isoBusemann_eq_sub (leftTrans γ) ξ hm'

/-- Uniform bound `|freeBusemann γ ξ| ≤ FreeGroup.norm γ`. -/
lemma abs_freeBusemann_le (γ : FreeGroup X) (ξ : TreeBoundary X) :
    |freeBusemann γ ξ| ≤ (FreeGroup.norm γ : ℤ) := by
  simpa [freeBusemann_def, leftTrans_apply, mul_one] using abs_isoBusemann_le (leftTrans γ) ξ

/-- Tail alignment of `ray (freeSmul γ ξ)` with `γ * ray ξ m` once `FreeGroup.norm γ ≤ m`. -/
lemma ray_freeSmul_map_ray (γ : FreeGroup X) (ξ : TreeBoundary X) {m : ℕ}
    (hm : FreeGroup.norm γ ≤ m) :
    ray (freeSmul γ ξ) (FreeGroup.norm (γ * ray ξ m)) = γ * ray ξ m := by
  have hm' : FreeGroup.norm (leftTrans γ 1) ≤ m := by
    simpa [leftTrans_apply, mul_one] using hm
  simpa [freeSmul_def, leftTrans_apply] using ray_isoSmul_map_ray (leftTrans γ) ξ hm'

/-- Cylinder transport `ξ ∈ cyl u → freeSmul γ ξ ∈ cyl (γ * u)` when `norm γ ≤ norm u`. -/
lemma freeSmul_mem_cyl_of_le (γ : FreeGroup X) {u : FreeGroup X}
    (hu : FreeGroup.norm γ ≤ FreeGroup.norm u) {ξ : TreeBoundary X} (hξ : ξ ∈ cyl u) :
    freeSmul γ ξ ∈ cyl (γ * u) := by
  have hu' : FreeGroup.norm (leftTrans γ 1) ≤ FreeGroup.norm u := by
    simpa [leftTrans_apply, mul_one] using hu
  simpa [freeSmul_def, leftTrans_apply] using isoSmul_mem_cyl_of_le (leftTrans γ) hu' hξ

/-- Preimage of deep cylinders under `freeSmul γ` when `2 * FreeGroup.norm γ ≤ FreeGroup.norm u`.
-/
lemma freeSmul_preimage_cyl_eq (γ : FreeGroup X) {u : FreeGroup X}
    (hu : 2 * FreeGroup.norm γ ≤ FreeGroup.norm u) :
    freeSmul γ ⁻¹' cyl (γ * u) = cyl u := by
  have hu' : 2 * FreeGroup.norm (leftTrans γ 1) ≤ FreeGroup.norm u := by
    simpa [leftTrans_apply, mul_one] using hu
  exact isoSmul_preimage_cyl_eq (leftTrans γ) hu'

/-- Image of deep cylinders under `freeSmul γ` when `2 * FreeGroup.norm γ ≤ FreeGroup.norm u`. -/
lemma freeSmul_image_cyl_eq (γ : FreeGroup X) {u : FreeGroup X}
    (hu : 2 * FreeGroup.norm γ ≤ FreeGroup.norm u) :
    freeSmul γ '' cyl u = cyl (γ * u) := by
  have hu' : 2 * FreeGroup.norm (leftTrans γ 1) ≤ FreeGroup.norm u := by
    simpa [leftTrans_apply, mul_one] using hu
  exact isoSmul_image_cyl_eq (leftTrans γ) hu'

/-- Exact reduced word of the `n`-th vertex along `ray ξ`: the first `n` letters of `ξ.seq`. -/
lemma toWord_ray (ξ : TreeBoundary X) : ∀ n : ℕ, (ray ξ n).toWord = (List.range n).map ξ.seq
  | 0 => by simp [ray_zero]
  | n + 1 => by
    have hinv_inv : ∀ w : FreeGroup X, w.toWord = FreeGroup.invRev (w⁻¹.toWord) := fun w ↦ by simp
    have hinvRev : ∀ l : List (X × Bool), FreeGroup.invRev l = (l.map invLetter).reverse :=
      fun l ↦ by
        rw [FreeGroup.invRev, List.map_congr_left fun p _ ↦ ?_]
        rcases p with ⟨a, s⟩
        rfl
    rw [hinv_inv, toWord_inv_ray_succ ξ n, hinvRev, List.map_cons, List.reverse_cons,
      ← hinvRev, ← hinv_inv, toWord_ray ξ n, invLetter_invLetter, List.range_succ, List.map_append,
      List.map_singleton]

/-- Reduced word length of `ray ξ n` equals `n`. -/
@[simp] lemma length_toWord_ray (ξ : TreeBoundary X) (n : ℕ) : (ray ξ n).toWord.length = n := by
  rw [toWord_ray, List.length_map, List.length_range]

/-- The `k`-th letter of `(ray ξ n).toWord` for `k < n` is `ξ.seq k`. -/
lemma getElem_toWord_ray {ξ : TreeBoundary X} {k n : ℕ} (hk : k < n) :
    (ray ξ n).toWord[k]'(by rw [length_toWord_ray]; exact hk) = ξ.seq k := by
  simp [toWord_ray]

/-- Taking the first `k` letters of `(ray ξ n).toWord` for `k ≤ n` yields `(ray ξ k).toWord`. -/
lemma take_toWord_ray (ξ : TreeBoundary X) {k n : ℕ} (hkn : k ≤ n) :
    (ray ξ n).toWord.take k = (ray ξ k).toWord := by
  rw [toWord_ray, toWord_ray]
  apply List.ext_getElem
  · simp [Nat.min_eq_left hkn]
  · intro i hi₁ hi₂
    simp

/-- For `m ≥ FreeGroup.norm u`, the longest common prefix `FreeGroup.lcp u (ray ξ m)` stabilizes at
`FreeGroup.lcp u (ray ξ (FreeGroup.norm u))`. -/
lemma lcp_ray_eq_of_le (u : FreeGroup X) (ξ : TreeBoundary X) {m : ℕ} (hm : FreeGroup.norm u ≤ m) :
    FreeGroup.lcp u (ray ξ m) = FreeGroup.lcp u (ray ξ (FreeGroup.norm u)) := by
  have hle : ∀ {a b : ℕ}, FreeGroup.norm u ≤ a → FreeGroup.norm u ≤ b →
      (ray ξ a).toWord.take (FreeGroup.norm u) = (ray ξ b).toWord.take (FreeGroup.norm u) →
      FreeGroup.lcp u (ray ξ a) ≤ FreeGroup.lcp u (ray ξ b) := by
    intro a b _ hb htake
    set k := FreeGroup.lcp u (ray ξ a)
    have hku : k ≤ u.toWord.length := FreeGroup.lcp_le_length_left u (ray ξ a)
    have hku' : k ≤ FreeGroup.norm u := hku
    have hkb : k ≤ (ray ξ b).toWord.length := by rw [length_toWord_ray]; omega
    rw [FreeGroup.le_lcp_iff]
    refine ⟨hku, hkb, ?_⟩
    have htake_a : (ray ξ a).toWord.take k = u.toWord.take k := (FreeGroup.take_lcp_eq u _).symm
    have h1 : ((ray ξ b).toWord.take (FreeGroup.norm u)).take k = (ray ξ b).toWord.take k := by
      rw [List.take_take, Nat.min_eq_left hku']
    have h2 : ((ray ξ a).toWord.take (FreeGroup.norm u)).take k = (ray ξ a).toWord.take k := by
      rw [List.take_take, Nat.min_eq_left hku']
    rw [← h1, ← htake, h2, htake_a]
  exact le_antisymm
    (hle hm le_rfl (by rw [take_toWord_ray ξ hm, take_toWord_ray ξ le_rfl]))
    (hle le_rfl hm (by rw [take_toWord_ray ξ hm, take_toWord_ray ξ le_rfl]))

/-- Exact formula expressing `freeBusemann γ⁻¹ ξ` in terms of `FreeGroup.norm γ` and the Gromov
product `FreeGroup.lcp γ (ray ξ (FreeGroup.norm γ))`. -/
theorem freeBusemann_inv_eq_norm_sub_two_mul_lcp (γ : FreeGroup X) (ξ : TreeBoundary X) :
    freeBusemann γ⁻¹ ξ =
      (FreeGroup.norm γ : ℤ) - 2 * (FreeGroup.lcp γ (ray ξ (FreeGroup.norm γ)) : ℤ) := by
  set n := FreeGroup.norm γ
  have hnorm_inv : FreeGroup.norm γ⁻¹ = n := FreeGroup.norm_inv_eq
  rw [freeBusemann_eq_sub γ⁻¹ ξ (m := n) (le_of_eq hnorm_inv)]
  have hid := FreeGroup.norm_inv_mul_add_two_mul_lcp γ (ray ξ n)
  rw [norm_ray ξ n] at hid
  change (FreeGroup.norm (γ⁻¹ * ray ξ n) : ℤ) - (n : ℤ) =
    (n : ℤ) - 2 * (FreeGroup.lcp γ (ray ξ n) : ℤ)
  omega

/-- Left translation by `γ⁻¹` sends a ray of Gromov product `i` with `γ` to a ray of Gromov
product `norm γ - i` with `γ⁻¹`. -/
theorem lcp_inv_ray_freeSmul_inv (γ : FreeGroup X) (ξ : TreeBoundary X) :
    FreeGroup.lcp γ⁻¹ (ray (freeSmul γ⁻¹ ξ) (FreeGroup.norm γ)) =
      FreeGroup.norm γ - FreeGroup.lcp γ (ray ξ (FreeGroup.norm γ)) := by
  set n := FreeGroup.norm γ
  set i := FreeGroup.lcp γ (ray ξ n)
  have hin : i ≤ n := FreeGroup.lcp_le_length_left γ (ray ξ n)
  set m := 2 * n
  set v := γ⁻¹ * ray ξ m
  have hlcp_m : FreeGroup.lcp γ (ray ξ m) = i := lcp_ray_eq_of_le γ ξ (by omega)
  have hlen_inv : γ⁻¹.toWord.length = n := FreeGroup.norm_inv_eq (x := γ)
  have hword_v : v.toWord = γ⁻¹.toWord.take (n - i) ++ (ray ξ m).toWord.drop i := by
    have hmul := FreeGroup.toWord_mul_eq_take_append_drop γ⁻¹ (ray ξ m)
    have hinv_inv : (γ⁻¹)⁻¹ = γ := inv_inv γ
    rw [hinv_inv, hlcp_m, hlen_inv] at hmul
    exact hmul
  have hlen_v : FreeGroup.norm v = 3 * n - 2 * i := by
    have h := congrArg List.length hword_v
    rw [List.length_append, List.length_take, List.length_drop, hlen_inv, length_toWord_ray,
      Nat.min_eq_left (Nat.sub_le _ _)] at h
    have hv_norm : FreeGroup.norm v = v.toWord.length := rfl
    have hm : m = 2 * n := rfl
    rw [hv_norm, h, hm]
    omega
  have hnv : n ≤ FreeGroup.norm v := by omega
  have hray_v : ray (freeSmul γ⁻¹ ξ) (FreeGroup.norm v) = v :=
    ray_freeSmul_map_ray γ⁻¹ ξ (m := m) (by rw [FreeGroup.norm_inv_eq]; omega)
  have htake_ray : (ray (freeSmul γ⁻¹ ξ) n).toWord = v.toWord.take n := by
    have h := take_toWord_ray (freeSmul γ⁻¹ ξ) hnv
    rw [hray_v] at h
    exact h.symm
  have htake_ni : (ray (freeSmul γ⁻¹ ξ) n).toWord.take (n - i) = γ⁻¹.toWord.take (n - i) := by
    rw [htake_ray, hword_v, List.take_take, Nat.min_eq_left (Nat.sub_le _ _),
      List.take_append_of_le_length
        (by rw [List.length_take, hlen_inv, Nat.min_eq_left (Nat.sub_le _ _)]),
      List.take_take, min_self]
  have hle_ni : n - i ≤ FreeGroup.lcp γ⁻¹ (ray (freeSmul γ⁻¹ ξ) n) := by
    rw [FreeGroup.le_lcp_iff]
    refine ⟨by rw [hlen_inv]; omega, by rw [length_toWord_ray]; omega, htake_ni.symm⟩
  by_cases hi0 : i = 0
  · rw [hi0, Nat.sub_zero]
    have hle_top : FreeGroup.lcp γ⁻¹ (ray (freeSmul γ⁻¹ ξ) n) ≤ n :=
      (FreeGroup.lcp_le_length_left γ⁻¹ _).trans_eq hlen_inv
    omega
  · by_contra hne
    have hlt_ni : n - i + 1 ≤ FreeGroup.lcp γ⁻¹ (ray (freeSmul γ⁻¹ ξ) n) := by omega
    obtain ⟨_, _, htake_eq⟩ := FreeGroup.le_lcp_iff.mp hlt_ni
    have hlt_n : n - i < n := by omega
    have hidx₁ : n - i < γ⁻¹.toWord.length := by rw [hlen_inv]; exact hlt_n
    have hidx₂ : n - i < (ray (freeSmul γ⁻¹ ξ) n).toWord.length := by
      rw [length_toWord_ray]; exact hlt_n
    have hget_eq : γ⁻¹.toWord[n - i]'hidx₁ = (ray (freeSmul γ⁻¹ ξ) n).toWord[n - i]'hidx₂ := by
      have hg1 : (γ⁻¹.toWord.take (n - i + 1))[n - i]'(by rw [List.length_take]; omega) =
          γ⁻¹.toWord[n - i]'hidx₁ := List.getElem_take
      have hg2 : ((ray (freeSmul γ⁻¹ ξ) n).toWord.take (n - i + 1))[n - i]'(by
          rw [List.length_take]; omega) =
          (ray (freeSmul γ⁻¹ ξ) n).toWord[n - i]'hidx₂ := List.getElem_take
      rw [← hg1, ← hg2]
      congr 1
    have hget_ray : (ray (freeSmul γ⁻¹ ξ) n).toWord[n - i]'hidx₂ = ξ.seq i := by
      have hlen_t : (γ⁻¹.toWord.take (n - i)).length = n - i := by
        rw [List.length_take, hlen_inv]; omega
      have hidxv : n - i < v.toWord.length := by change n - i < FreeGroup.norm v; omega
      have h1 : (ray (freeSmul γ⁻¹ ξ) n).toWord[n - i]'hidx₂ = v.toWord[n - i]'hidxv := by
        have hv1 := congrArg (fun l : List (X × Bool) ↦ l[n - i]?) htake_ray
        rw [List.getElem?_eq_getElem hidx₂, List.getElem?_take_of_lt hlt_n,
          List.getElem?_eq_getElem hidxv] at hv1
        exact Option.some.inj hv1
      rw [h1]
      simp only [hword_v, List.getElem_append_right (List.length_take_le _ _), hlen_t,
        Nat.sub_self, List.getElem_drop, Nat.add_zero]
      exact getElem_toWord_ray (ξ := ξ) (by omega)
    have hget_inv : γ⁻¹.toWord[n - i]'hidx₁ = invLetter (ξ.seq (i - 1)) := by
      have hinvRev : ∀ l : List (X × Bool), FreeGroup.invRev l = (l.map invLetter).reverse :=
        fun l ↦ by
          rw [FreeGroup.invRev, List.map_congr_left fun p _ ↦ ?_]
          rcases p with ⟨a, s⟩
          rfl
      have hw_inv : γ⁻¹.toWord = (γ.toWord.map invLetter).reverse := by
        rw [FreeGroup.toWord_inv, hinvRev]
      have hidx_rev : γ.toWord.length - 1 - (n - i) = i - 1 := by
        change n - 1 - (n - i) = i - 1; omega
      have hi1_lt : i - 1 < γ.toWord.length := by change i - 1 < n; omega
      have hget_rev : γ⁻¹.toWord[n - i]'hidx₁ = invLetter (γ.toWord[i - 1]'hi1_lt) := by
        simp only [hw_inv, List.getElem_reverse, List.length_map, List.getElem_map]
        congr 1
        simp only [hidx_rev]
      rw [hget_rev]
      have htake_lcp := FreeGroup.take_lcp_eq γ (ray ξ n)
      have hi1_take : i - 1 < (γ.toWord.take i).length := by
        rw [List.length_take]; change i - 1 < min i n; omega
      have h1 : γ.toWord[i - 1]'hi1_lt = (γ.toWord.take i)[i - 1]'hi1_take :=
        (List.getElem_take).symm
      have h2 : (ray ξ n).toWord[i - 1]'(by rw [length_toWord_ray]; omega) =
          ((ray ξ n).toWord.take i)[i - 1]'(by rw [← htake_lcp]; exact hi1_take) :=
        (List.getElem_take).symm
      have h3 : γ.toWord[i - 1]'hi1_lt =
          (ray ξ n).toWord[i - 1]'(by rw [length_toWord_ray]; omega) := by
        rw [h1, h2]
        congr 1
      rw [h3, getElem_toWord_ray (ξ := ξ) (by omega)]
    rw [hget_inv, hget_ray] at hget_eq
    have hred := ξ.reduced (i - 1)
    rw [show i - 1 + 1 = i by omega] at hred
    exact hred hget_eq.symm

section MeasureProps

variable [Fintype X]

/-- Radon--Nikodym derivative of `Measure.map (freeSmul γ) (visualMeasure X)` with respect to
`visualMeasure X`. -/
noncomputable def freeVisualJac (γ : FreeGroup X) (η : TreeBoundary X) : ℝ≥0∞ :=
  isoVisualJac (leftTrans γ) η

/-- Definitional unfolding of `freeVisualJac`. -/
lemma freeVisualJac_def (γ : FreeGroup X) (η : TreeBoundary X) :
    freeVisualJac γ η = isoVisualJac (leftTrans γ) η := rfl

/-- Exponential formula for `freeVisualJac γ η` in terms of `freeBusemann`. -/
lemma freeVisualJac_eq_ofReal (γ : FreeGroup X) (η : TreeBoundary X) :
    freeVisualJac γ η =
      ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (-freeBusemann γ⁻¹ η)) := by
  rw [freeVisualJac_def, isoVisualJac_def, freeBusemann_def, leftTrans_inv]

/-- Borel measurability of `freeVisualJac γ`. -/
lemma measurable_freeVisualJac (γ : FreeGroup X) : Measurable (freeVisualJac γ) :=
  measurable_isoVisualJac (leftTrans γ)

/-- Local constancy of `freeVisualJac γ`. -/
lemma isLocallyConstant_freeVisualJac (γ : FreeGroup X) : IsLocallyConstant (freeVisualJac γ) :=
  isLocallyConstant_isoVisualJac (leftTrans γ)

/-- Strict positivity of `freeVisualJac γ η` whenever `1 ≤ Fintype.card X`. -/
lemma freeVisualJac_pos (hX : 1 ≤ Fintype.card X) (γ : FreeGroup X) (η : TreeBoundary X) :
    0 < freeVisualJac γ η :=
  isoVisualJac_pos hX (leftTrans γ) η

/-- Finiteness of `freeVisualJac γ η` in `ℝ≥0∞`. -/
lemma freeVisualJac_ne_top (γ : FreeGroup X) (η : TreeBoundary X) :
    freeVisualJac γ η ≠ ∞ :=
  isoVisualJac_ne_top (leftTrans γ) η

/-- Uniform upper bound `freeVisualJac γ η ≤ (2 |X| - 1) ^ FreeGroup.norm γ`. -/
lemma freeVisualJac_le (hX : 1 ≤ Fintype.card X) (γ : FreeGroup X) (η : TreeBoundary X) :
    freeVisualJac γ η ≤
      ENNReal.ofReal (((2 * Fintype.card X - 1 : ℕ) : ℝ) ^ (FreeGroup.norm γ)) := by
  simpa [freeVisualJac_def, leftTrans_apply, mul_one] using isoVisualJac_le hX (leftTrans γ) η

/-- Pushforward of `visualMeasure X` under left translation `freeSmul γ` equals
`(visualMeasure X).withDensity (freeVisualJac γ)`. -/
theorem map_freeSmul_visualMeasure (hX : 1 ≤ Fintype.card X) (γ : FreeGroup X) :
    Measure.map (freeSmul γ) (visualMeasure X) =
      (visualMeasure X).withDensity (freeVisualJac γ) :=
  map_isoSmul_visualMeasure hX (leftTrans γ)

/-- Quasi-measure-preservation of `visualMeasure X` under left translation `freeSmul γ`. -/
lemma quasiMeasurePreserving_freeSmul (hX : 1 ≤ Fintype.card X) (γ : FreeGroup X) :
    QuasiMeasurePreserving (freeSmul γ) (visualMeasure X) (visualMeasure X) :=
  quasiMeasurePreserving_isoSmul hX (leftTrans γ)

/-- Almost-everywhere Radon--Nikodym derivative of `Measure.map (freeSmul γ) (visualMeasure X)`
with respect to `visualMeasure X`. -/
theorem rnDeriv_map_freeSmul_visualMeasure (hX : 1 ≤ Fintype.card X) (γ : FreeGroup X) :
    (Measure.map (freeSmul γ) (visualMeasure X)).rnDeriv (visualMeasure X) =ᵐ[visualMeasure X]
      freeVisualJac γ :=
  rnDeriv_map_isoSmul_visualMeasure hX (leftTrans γ)

end MeasureProps

end FreeGroupBoundaryAction

end Group.BurgerMozes.TreeBoundary
