module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.ZMod.Basic

/-!
# Doignon's Theorem, Bell's Halfspace Lemma, and Colorful Doignon

This module develops Helly-type theorems for the integer lattice $\mathbb{Z}^d$ inside
Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), covering the canonical lattice
embedding `Convex.intToEuclidean`, Bell's $2^d$ halfspace lemma on finite integer boxes,
Doignon's theorem (`Convex.doignon_theorem`), De Loera–La Haye–Oliveros–Roldán-Pensado's
colorful Doignon theorem (`Convex.colorful_doignon`) with its finite-set and affine-lattice
versions, and nontrivial positive and $2^2 = 4$ sharpness witnesses in dimension $2$.

## Main declarations

- `Convex.intToEuclidean`, `Convex.intToEuclidean_def`, `Convex.intToEuclidean_apply`,
  `Convex.intToEuclidean_injective`: canonical embedding of $\mathbb{Z}^d$ into
  `EuclideanSpace ℝ (Fin d)`.
- `Convex.bell_halfspace_card_le_two_pow`: Bell's $2^d$ bound on minimal lattice-free families of
  closed halfspaces over a finite integer box.
- `Convex.doignon_theorem`, `Convex.doignon_theorem_eq`, `Convex.doignon_theorem_finset`:
  Doignon's Helly-type theorem for $\mathbb{Z}^d$.
- `Convex.colorful_doignon`, `Convex.colorful_doignon_finset`, `Convex.colorful_doignon_affine`:
  the De Loera–La Haye–Oliveros–Roldán-Pensado colorful Doignon theorem.
- `Convex.exists_five_convex_inter_nontrivial_lattice_fin_two`,
  `Convex.exists_colorful_doignon_nontrivial_fin_two`,
  `Convex.exists_three_inter_lattice_and_empty_four_fin_two`: positive nontrivial $d = 2$
  witnesses and $2^2 = 4$ sharpness witness.
-/

@[expose] public section

open Set Finset
open scoped Pointwise InnerProductSpace

namespace Convex

/-! ### Canonical integer lattice embedding and finite lattice boxes -/

/-- The canonical additive embedding `(Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d)` sending an
integer lattice vector `z` to the real Euclidean vector `i ↦ (z i : ℝ)`. -/
def intToEuclidean {d : ℕ} : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  map_zero' := by ext i; simp
  map_add' z w := by ext i; simp

/-- Definitional unfolding of `Convex.intToEuclidean`. -/
theorem intToEuclidean_def {d : ℕ} (z : Fin d → ℤ) :
    intToEuclidean z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `Convex.intToEuclidean`. -/
@[simp, grind =]
theorem intToEuclidean_apply {d : ℕ} (z : Fin d → ℤ) (i : Fin d) :
    intToEuclidean z i = (z i : ℝ) :=
  rfl

/-- Injectivity of the canonical lattice embedding `Convex.intToEuclidean`. -/
theorem intToEuclidean_injective {d : ℕ} : Function.Injective (intToEuclidean (d := d)) := by
  intro z w hzw
  ext i
  exact Int.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hzw)

private lemma finite_int_box (d N : ℕ) :
    ({z : Fin d → ℤ | ∀ j, |z j| ≤ (N : ℤ)} : Set (Fin d → ℤ)).Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun _ hz j ↦
    abs_le.mp (hz j)

private lemma finite_intToEuclidean_preimage_of_isCompact {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsCompact P) :
    (intToEuclidean ⁻¹' P).Finite := by
  obtain ⟨C, hC⟩ := hP.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let N : ℕ := Int.toNat ⌈max C 0⌉
  refine (finite_int_box d N).subset fun z hz ↦ ?_
  have hnorm : ‖intToEuclidean z‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC hz
  have hCN : C ≤ (N : ℝ) := by
    have h1 : C ≤ (⌈max C 0⌉ : ℝ) := (le_max_left C 0).trans (Int.le_ceil _)
    have hnonneg : 0 ≤ ⌈max C 0⌉ := by
      have : (0 : ℝ) ≤ (⌈max C 0⌉ : ℝ) := (le_max_right C 0).trans (Int.le_ceil _)
      exact_mod_cast this
    have hN : (N : ℝ) = (⌈max C 0⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnonneg
    exact h1.trans_eq hN.symm
  intro j
  have hcoord_sq : (z j : ℝ) ^ 2 ≤ ‖intToEuclidean z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa using Finset.single_le_sum (f := fun i : Fin d ↦ (intToEuclidean z i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hcoord : |(z j : ℝ)| ≤ ‖intToEuclidean z‖ := by
    rw [← sq_abs] at hcoord_sq
    exact le_of_sq_le_sq hcoord_sq (norm_nonneg _)
  have habs : |(z j : ℝ)| ≤ (N : ℝ) := hcoord.trans (hnorm.trans hCN)
  exact_mod_cast habs

/-! ### Bell's halfspace lemma -/

private lemma bell_relax_step {d n : ℕ} {S : Set (Fin d → ℤ)} (hSfin : S.Finite)
    {a : Fin n → EuclideanSpace ℝ (Fin d)} {b : Fin n → ℝ}
    (hempty : ∀ z ∈ S, ¬ ∀ k : Fin n, ⟪a k, intToEuclidean z⟫_ℝ ≤ b k)
    (hdrop : ∀ k : Fin n, ∃ z ∈ S, ∀ j : Fin n, j ≠ k → ⟪a j, intToEuclidean z⟫_ℝ ≤ b j) :
    ∀ r : ℕ, r ≤ n →
      ∃ (m : Fin n → ℝ) (z : Fin n → Fin d → ℤ),
        (∀ k : Fin n, k.1 < r →
          b k < m k ∧ z k ∈ S ∧ ⟪a k, intToEuclidean (z k)⟫_ℝ = m k ∧
          (∀ j : Fin n, j.1 < r → j ≠ k → ⟪a j, intToEuclidean (z k)⟫_ℝ < m j) ∧
          (∀ j : Fin n, r ≤ j.1 → j ≠ k → ⟪a j, intToEuclidean (z k)⟫_ℝ ≤ b j)) ∧
        (∀ w ∈ S,
          (∀ k : Fin n, k.1 < r → ⟪a k, intToEuclidean w⟫_ℝ < m k) →
          (∀ k : Fin n, r ≤ k.1 → ⟪a k, intToEuclidean w⟫_ℝ ≤ b k) → False) := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨b, fun _ ↦ 0, fun k hk ↦ absurd hk (Nat.not_lt_zero _), ?_⟩
    intro w hw _ hle
    exact hempty w hw fun k ↦ hle k (Nat.zero_le _)
  | succ r ih =>
    obtain ⟨m, z, hkz, hno⟩ := ih (Nat.le_of_succ_le hr)
    let r₀ : Fin n := ⟨r, hr⟩
    let T : Set (Fin d → ℤ) :=
      {w ∈ S | (∀ k : Fin n, k.1 < r → ⟪a k, intToEuclidean w⟫_ℝ < m k) ∧
        (∀ k : Fin n, r + 1 ≤ k.1 → ⟪a k, intToEuclidean w⟫_ℝ ≤ b k)}
    have hTne : T.Nonempty := by
      obtain ⟨w, hwS, hwdrop⟩ := hdrop r₀
      have hne_of : ∀ k : Fin n, k.1 < r ∨ r + 1 ≤ k.1 → k ≠ r₀ := fun k hk heq ↦ by
        have hval := congrArg Fin.val heq; dsimp [r₀] at hval; omega
      exact ⟨w, hwS, fun k hkr ↦ (hwdrop k (hne_of k (Or.inl hkr))).trans_lt (hkz k hkr).1,
        fun k hkr ↦ hwdrop k (hne_of k (Or.inr hkr))⟩
    have hTfin : T.Finite := hSfin.subset fun _ hw ↦ hw.1
    obtain ⟨zr, hzrT, hzr_min⟩ :=
      hTfin.toFinset.exists_min_image (fun w ↦ ⟪a r₀, intToEuclidean w⟫_ℝ)
        (Set.Finite.toFinset_nonempty hTfin |>.mpr hTne)
    rw [Set.Finite.mem_toFinset] at hzrT
    let m' : Fin n → ℝ := Function.update m r₀ ⟪a r₀, intToEuclidean zr⟫_ℝ
    let z' : Fin n → Fin d → ℤ := Function.update z r₀ zr
    have hbm : b r₀ < ⟪a r₀, intToEuclidean zr⟫_ℝ := by
      by_contra hle
      push Not at hle
      refine hno zr hzrT.1 hzrT.2.1 fun k hk ↦ ?_
      rcases eq_or_lt_of_le hk with hkr | hlt
      · have hkr₀ : k = r₀ := Fin.ext hkr.symm
        simpa [hkr₀] using hle
      · exact hzrT.2.2 k hlt
    refine ⟨m', z', fun k hk ↦ ?_, fun w hw hlt hle ↦ ?_⟩
    · by_cases hkr : k = r₀
      · subst hkr
        refine ⟨by simpa [m'] using hbm, by simpa [z'] using hzrT.1, by simp [m', z'],
          fun j hj hjne ↦ ?_, fun j hj _ ↦ ?_⟩
        · have hjr : j.1 < r := by
            have hne_val : j.1 ≠ r := fun h ↦ hjne (Fin.ext h)
            omega
          simpa [m', hjne, z'] using hzrT.2.1 j hjr
        · simpa [z'] using hzrT.2.2 j hj
      · have hkr_lt : k.1 < r := by
          have hne_val : k.1 ≠ r := fun h ↦ hkr (Fin.ext h)
          omega
        obtain ⟨hmk, hzkS, heqm, hlt_prev, hle_next⟩ := hkz k hkr_lt
        refine ⟨by simpa [m', hkr] using hmk, by simpa [z', hkr] using hzkS,
          by simpa [m', z', hkr] using heqm, fun j hj hjne ↦ ?_, fun j hj hjne ↦ ?_⟩
        · by_cases hjr : j = r₀
          · have h1 : ⟪a r₀, intToEuclidean (z k)⟫_ℝ ≤ b r₀ :=
              hle_next r₀ (le_refl r) (Ne.symm hkr)
            have h2 : b r₀ < m' r₀ := by simpa [m'] using hbm
            simpa [hjr, z', hkr] using h1.trans_lt h2
          · have hjr_lt : j.1 < r := by
              have hne_val : j.1 ≠ r := fun h ↦ hjr (Fin.ext h)
              omega
            simpa [m', z', hkr, hjr] using hlt_prev j hjr_lt hjne
        · simpa [z', hkr] using hle_next j (Nat.le_of_succ_le hj) hjne
    · have hwT : w ∈ T := by
        refine ⟨hw, fun k hkr ↦ ?_, hle⟩
        have hne : k ≠ r₀ := fun h ↦ by
          have hval := congrArg Fin.val h; dsimp [r₀] at hval; omega
        simpa [m', hne] using hlt k (Nat.lt_succ_of_lt hkr)
      have hmin_w := hzr_min w (hTfin.mem_toFinset.mpr hwT)
      have hlt_r₀ : ⟪a r₀, intToEuclidean w⟫_ℝ < m' r₀ := hlt r₀ (Nat.lt_succ_self r)
      simp only [m', Function.update_self] at hlt_r₀
      linarith

/-- **Bell's halfspace lemma**: let `I` be a finite index type of closed halfspaces
`{x : EuclideanSpace ℝ (Fin d) | ⟪a i, x⟫_ℝ ≤ b i}` and let
`S = {z : Fin d → ℤ | ∀ j, |z j| ≤ (N : ℤ)}` be a finite integer coordinate box. If the total
intersection of the halfspaces contains no point of `intToEuclidean '' S`, while omitting any
single halfspace `i : I` leaves a point of `intToEuclidean '' S` in the remaining intersection,
then `Fintype.card I ≤ 2 ^ d`. -/
theorem bell_halfspace_card_le_two_pow {d : ℕ} {I : Type*} [Fintype I] {N : ℕ}
    {a : I → EuclideanSpace ℝ (Fin d)} {b : I → ℝ}
    (hempty :
      (⋂ i : I, {x : EuclideanSpace ℝ (Fin d) | ⟪a i, x⟫_ℝ ≤ b i}) ∩
        (intToEuclidean '' {z : Fin d → ℤ | ∀ j, |z j| ≤ (N : ℤ)}) = ∅)
    (hdrop : ∀ i : I,
      ((⋂ (k : I) (_ : k ≠ i), {x : EuclideanSpace ℝ (Fin d) | ⟪a k, x⟫_ℝ ≤ b k}) ∩
        (intToEuclidean '' {z : Fin d → ℤ | ∀ j, |z j| ≤ (N : ℤ)})).Nonempty) :
    Fintype.card I ≤ 2 ^ d := by
  classical
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let S : Set (Fin d → ℤ) := {z : Fin d → ℤ | ∀ j, |z j| ≤ (N : ℤ)}
  have hSfin : S.Finite := finite_int_box d N
  have hempty' : ∀ z ∈ S, ¬ ∀ k : Fin n, ⟪a (e k), intToEuclidean z⟫_ℝ ≤ b (e k) := by
    intro z hz hle
    have hmem : intToEuclidean z ∈
        (⋂ i : I, {x : EuclideanSpace ℝ (Fin d) | ⟪a i, x⟫_ℝ ≤ b i}) ∩
          (intToEuclidean '' S) := by
      refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, z, hz, rfl⟩
      simpa using hle (e.symm i)
    rw [hempty] at hmem
    exact hmem
  have hdrop' : ∀ k : Fin n, ∃ z ∈ S, ∀ j : Fin n, j ≠ k →
      ⟪a (e j), intToEuclidean z⟫_ℝ ≤ b (e j) := by
    intro k
    obtain ⟨_, hmem, z, hzS, rfl⟩ := hdrop (e k)
    refine ⟨z, hzS, fun j hjk ↦ ?_⟩
    have hj_mem := Set.mem_iInter.mp hmem (e j)
    exact Set.mem_iInter.mp hj_mem (e.injective.ne hjk)
  obtain ⟨m, z, hkz, hno⟩ := bell_relax_step hSfin hempty' hdrop' n (le_refl n)
  let parity : Fin n → (Fin d → ZMod 2) := fun k j ↦ (z k j : ZMod 2)
  have hinj : Function.Injective parity := by
    intro k₁ k₂ hpar
    by_contra hne
    have heven : ∀ j : Fin d, (2 : ℤ) ∣ z k₁ j + z k₂ j := fun j ↦ by
      change ((2 : ℕ) : ℤ) ∣ z k₁ j + z k₂ j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add]
      have hj := congrFun hpar j
      dsimp [parity] at hj
      rw [← hj, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    let w : Fin d → ℤ := fun j ↦ (z k₁ j + z k₂ j) / 2
    have h2w : ∀ j : Fin d, 2 * w j = z k₁ j + z k₂ j := fun j ↦ Int.mul_ediv_cancel' (heven j)
    have hwS : w ∈ S := fun j ↦ by
      have hz₁ : |z k₁ j| ≤ (N : ℤ) := (hkz k₁ k₁.2).2.1 j
      have hz₂ : |z k₂ j| ≤ (N : ℤ) := (hkz k₂ k₂.2).2.1 j
      have h2abs : 2 * |w j| ≤ 2 * (N : ℤ) := by
        calc 2 * |w j| = |2 * w j| := by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
          _ = |z k₁ j + z k₂ j| := by rw [h2w j]
          _ ≤ |z k₁ j| + |z k₂ j| := abs_add_le _ _
          _ ≤ (N : ℤ) + (N : ℤ) := add_le_add hz₁ hz₂
          _ = 2 * (N : ℤ) := (two_mul (N : ℤ)).symm
      omega
    have heuc_2w : (2 : ℝ) • intToEuclidean w = intToEuclidean (z k₁) + intToEuclidean (z k₂) := by
      have hzw : (2 : ℕ) • w = z k₁ + z k₂ := by
        ext j
        simp only [Pi.smul_apply, Pi.add_apply]
        exact h2w j
      have hmap := congrArg (intToEuclidean (d := d)) hzw
      simpa [map_nsmul, map_add, two_smul] using hmap
    refine hno w hwS (fun k _ ↦ ?_) (fun k hk ↦ absurd hk (not_le_of_gt k.2))
    have hinner : 2 * ⟪a (e k), intToEuclidean w⟫_ℝ =
        ⟪a (e k), intToEuclidean (z k₁)⟫_ℝ + ⟪a (e k), intToEuclidean (z k₂)⟫_ℝ := by
      calc 2 * ⟪a (e k), intToEuclidean w⟫_ℝ
          = ⟪a (e k), (2 : ℝ) • intToEuclidean w⟫_ℝ := by rw [real_inner_smul_right]
        _ = ⟪a (e k), intToEuclidean (z k₁) + intToEuclidean (z k₂)⟫_ℝ := by rw [heuc_2w]
        _ = ⟪a (e k), intToEuclidean (z k₁)⟫_ℝ + ⟪a (e k), intToEuclidean (z k₂)⟫_ℝ :=
            inner_add_right _ _ _
    have h1 : ⟪a (e k), intToEuclidean (z k₁)⟫_ℝ ≤ m k := by
      by_cases hkk₁ : k = k₁
      · subst hkk₁; exact (hkz k k.2).2.2.1.le
      · exact ((hkz k₁ k₁.2).2.2.2.1 k k.2 hkk₁).le
    have h2 : ⟪a (e k), intToEuclidean (z k₂)⟫_ℝ ≤ m k := by
      by_cases hkk₂ : k = k₂
      · subst hkk₂; exact (hkz k k.2).2.2.1.le
      · exact ((hkz k₂ k₂.2).2.2.2.1 k k.2 hkk₂).le
    have hstrict : ⟪a (e k), intToEuclidean (z k₁)⟫_ℝ < m k ∨
        ⟪a (e k), intToEuclidean (z k₂)⟫_ℝ < m k := by
      by_cases hkk₁ : k = k₁
      · subst hkk₁; exact Or.inr ((hkz k₂ k₂.2).2.2.2.1 k k.2 hne)
      · exact Or.inl ((hkz k₁ k₁.2).2.2.2.1 k k.2 hkk₁)
    rcases hstrict with hlt | hlt <;> linarith
  have hcard := Fintype.card_le_of_injective parity hinj
  simpa [n, Fintype.card_fun, ZMod.card] using hcard

/-! ### Doignon's theorem -/

private lemma doignon_theorem_succ_two_pow {d : ℕ} {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 2 ^ d + 1)
    {C : ι → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ i, Convex ℝ (C i))
    (hJ : ∀ J : Finset ι, #J ≤ 2 ^ d →
      ((⋂ i ∈ J, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty) :
    ((⋂ i, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
  classical
  by_contra hempty_all
  rw [Set.not_nonempty_iff_eq_empty] at hempty_all
  have hdrop_wit : ∀ i : ι, ∃ y : Fin d → ℤ,
      ∀ k : ι, k ≠ i → intToEuclidean y ∈ C k := by
    intro i
    have hle : #(Finset.univ.erase i) ≤ 2 ^ d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard, Nat.add_sub_cancel]
    obtain ⟨_, hmem, y, rfl⟩ := hJ (Finset.univ.erase i) hle
    exact ⟨y, fun k hki ↦ Set.mem_iInter₂.mp hmem k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)⟩
  choose y hy using hdrop_wit
  let N : ℕ := Finset.univ.sup fun i : ι ↦ Finset.univ.sup fun j : Fin d ↦ (y i j).natAbs
  let S : Set (Fin d → ℤ) := {z : Fin d → ℤ | ∀ j, |z j| ≤ (N : ℤ)}
  have hSfin : S.Finite := finite_int_box d N
  have hyS : ∀ i : ι, y i ∈ S := fun i j ↦ by
    have hnat : (y i j).natAbs ≤ N :=
      le_trans (Finset.le_sup (f := fun j : Fin d ↦ (y i j).natAbs) (Finset.mem_univ j))
        (Finset.le_sup (f := fun i : ι ↦ Finset.univ.sup fun j : Fin d ↦ (y i j).natAbs)
          (Finset.mem_univ i))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hnat
  let K : ι → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ convexHull ℝ (C i ∩ (intToEuclidean '' S))
  have hK_sub : ∀ i, K i ⊆ C i := fun i ↦ convexHull_min Set.inter_subset_left (hconv i)
  have hK_conv : ∀ i, Convex ℝ (K i) := fun _ ↦ convex_convexHull ℝ _
  have hK_comp : ∀ i, IsCompact (K i) := fun i ↦
    ((hSfin.image intToEuclidean).subset Set.inter_subset_right).isCompact_convexHull ℝ
  have hyK : ∀ i k : ι, k ≠ i → intToEuclidean (y i) ∈ K k := fun i k hki ↦
    subset_convexHull ℝ _ ⟨hy i k hki, y i, hyS i, rfl⟩
  let S_fin : Finset (Fin d → ℤ) := hSfin.toFinset
  let SepIdx := {p : ι × S_fin // intToEuclidean p.2.1 ∉ K p.1}
  have hsep : ∀ p : SepIdx, ∃ a : EuclideanSpace ℝ (Fin d), ∃ b : ℝ,
      (∀ x ∈ K p.1.1, ⟪a, x⟫_ℝ ≤ b) ∧ b < ⟪a, intToEuclidean p.1.2.1⟫_ℝ := by
    intro ⟨⟨i, ⟨z, hz⟩⟩, hnot⟩
    obtain ⟨f, u, hKlt, hzgt⟩ :=
      geometric_hahn_banach_closed_point (hK_conv i) (hK_comp i).isClosed hnot
    let a : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
    refine ⟨a, u, fun x hx ↦ ?_, ?_⟩
    · have hfx : f x < u := hKlt x hx
      rw [← InnerProductSpace.toDual_symm_apply (x := x) (y := f)] at hfx
      exact hfx.le
    · simpa [a, InnerProductSpace.toDual_symm_apply] using hzgt
  choose a b ha hb using hsep
  let H : SepIdx → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦ {x | ⟪a p, x⟫_ℝ ≤ b p}
  have hall_empty : (⋂ p : SepIdx, H p) ∩ (intToEuclidean '' S) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨hp_mem, z, hzS, rfl⟩
    have hnot_all : ¬ ∀ i : ι, intToEuclidean z ∈ K i := by
      intro hmemK
      have hbad : intToEuclidean z ∈ (⋂ i, C i) ∩ Set.range (intToEuclidean (d := d)) :=
        ⟨Set.mem_iInter.mpr fun i ↦ hK_sub i (hmemK i), z, rfl⟩
      rw [hempty_all] at hbad
      exact hbad
    push Not at hnot_all
    obtain ⟨i, hi_not⟩ := hnot_all
    let p : SepIdx := ⟨(i, ⟨z, hSfin.mem_toFinset.mpr hzS⟩), hi_not⟩
    have hp_z : intToEuclidean z ∈ H p := Set.mem_iInter.mp hp_mem p
    exact absurd hp_z (not_le_of_gt (hb p))
  let Good : Finset (Finset SepIdx) :=
    Finset.univ.filter fun F ↦ (⋂ p ∈ F, H p) ∩ (intToEuclidean '' S) = ∅
  have hGood_ne : Good.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [Set.iInter_univ] using hall_empty⟩⟩
  obtain ⟨F, hF_mem, hF_min⟩ := Good.exists_min_image Finset.card hGood_ne
  have hF_empty : (⋂ p : F, H p.1) ∩ (intToEuclidean '' S) = ∅ := by
    have hF_eq : (⋂ p : F, H p.1) = ⋂ p ∈ F, H p := by ext x; simp
    rw [hF_eq]
    exact (Finset.mem_filter.mp hF_mem).2
  have hF_drop : ∀ p : F, ((⋂ (q : F) (_ : q ≠ p), H q.1) ∩ (intToEuclidean '' S)).Nonempty := by
    intro p
    have hcard_lt : #(F.erase p.1) < #F := Finset.card_erase_lt_of_mem p.2
    have hnot_good : F.erase p.1 ∉ Good := fun hmem ↦
      Nat.not_lt_of_ge (hF_min (F.erase p.1) hmem) hcard_lt
    have hne : ((⋂ q ∈ F.erase p.1, H q) ∩ (intToEuclidean '' S)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h0
      exact hnot_good (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    have heq : (⋂ (q : F) (_ : q ≠ p), H q.1) = ⋂ q ∈ F.erase p.1, H q := by
      ext x
      simp only [Set.mem_iInter, Subtype.forall, ne_eq, Finset.mem_erase]
      exact ⟨fun h q hq ↦ h q hq.2 (fun he ↦ hq.1 (congrArg Subtype.val he)),
        fun h q hq hne ↦ h q ⟨fun he ↦ hne (Subtype.ext he), hq⟩⟩
    rwa [heq]
  have hF_le : #F ≤ 2 ^ d := by
    have hbell := bell_halfspace_card_le_two_pow (I := F) (N := N)
      (a := fun p : F ↦ a p.1) (b := fun p : F ↦ b p.1) hF_empty hF_drop
    simpa only [Fintype.card_coe] using hbell
  have him_lt : #(F.image fun p : SepIdx ↦ p.1.1) < #(Finset.univ : Finset ι) := by
    rw [Finset.card_univ, hcard]
    exact (Finset.card_image_le.trans hF_le).trans_lt (Nat.lt_succ_self _)
  obtain ⟨i₀, -, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card him_lt
  have hy_in_F : intToEuclidean (y i₀) ∈ (⋂ p ∈ F, H p) ∩ (intToEuclidean '' S) := by
    refine ⟨Set.mem_iInter₂.mpr fun p hpF ↦ ?_, y i₀, hyS i₀, rfl⟩
    have hne_i₀ : p.1.1 ≠ i₀ := fun heq ↦
      hi₀_not (Finset.mem_image.mpr ⟨p, hpF, heq⟩)
    exact ha p _ (hyK i₀ p.1.1 hne_i₀)
  rw [(Finset.mem_filter.mp hF_mem).2] at hy_in_F
  exact hy_in_F

private lemma doignon_theorem_of_card {d : ℕ} :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] {C : ι → Set (EuclideanSpace ℝ (Fin d))},
      Fintype.card ι = n →
      (∀ i, Convex ℝ (C i)) →
      (∀ J : Finset ι, #J ≤ 2 ^ d →
        ((⋂ i ∈ J, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty) →
      ((⋂ i, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro ι _ C hcard _ hJ
    obtain ⟨_, _, z, rfl⟩ := hJ ∅ (by simp)
    refine ⟨intToEuclidean z, Set.mem_iInter.mpr fun i ↦ ?_, z, rfl⟩
    exact absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)
  | succ k ih =>
    intro ι _ C hcard hconv hJ
    rcases le_or_gt (Fintype.card ι) (2 ^ d) with hle | hgt
    · obtain ⟨x, hx, z, rfl⟩ := hJ Finset.univ (by simpa using hle)
      exact ⟨intToEuclidean z, Set.mem_iInter.mpr fun i ↦
        Set.mem_iInter₂.mp hx i (Finset.mem_univ i), z, rfl⟩
    · by_cases heq : Fintype.card ι = 2 ^ d + 1
      · exact doignon_theorem_succ_two_pow heq hconv hJ
      · classical
        have hge2 : 2 ^ d + 2 ≤ Fintype.card ι := by omega
        have hpos_pow : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
        have h3 : 3 ≤ Fintype.card ι := by omega
        have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨i₀⟩ := hne
        let ι' := {i : ι // i ≠ i₀}
        have hcard' : Fintype.card ι' = k := by
          rw [Fintype.card_subtype_compl, hcard]
          simp
        have hpos' : 0 < Fintype.card ι' := by omega
        obtain ⟨i₁⟩ := Fintype.card_pos_iff.mp hpos'
        let C' : ι' → Set (EuclideanSpace ℝ (Fin d)) :=
          fun i ↦ if i = i₁ then C i₀ ∩ C i₁.1 else C i.1
        have hconv' : ∀ i : ι', Convex ℝ (C' i) := fun i ↦ by
          dsimp [C']
          split_ifs
          · exact (hconv i₀).inter (hconv i₁.1)
          · exact hconv i.1
        have hJ' : ∀ J' : Finset ι', #J' ≤ 2 ^ d →
            ((⋂ i ∈ J', C' i) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
          intro J' hJ'card
          by_cases hi₁ : i₁ ∈ J'
          · let J₀ : Finset ι := insert i₀ (insert i₁.1 (J'.image Subtype.val))
            have hJ₀_card : #J₀ ≤ 2 ^ d + 1 := by
              have him_eq : insert i₁.1 (J'.image Subtype.val) = J'.image Subtype.val :=
                Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hi₁)
              rw [show J₀ = insert i₀ (J'.image Subtype.val) from by simp [J₀, him_eq]]
              exact (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right (Finset.card_image_le.trans hJ'card) 1)
            have hJ₀_wit : ((⋂ i ∈ J₀, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
              rcases lt_or_eq_of_le hJ₀_card with hlt | heq_card
              · exact hJ J₀ (Nat.le_of_lt_succ hlt)
              · obtain ⟨x, hx, z, rfl⟩ := doignon_theorem_succ_two_pow
                  (ι := J₀) (C := fun i : J₀ ↦ C i.1) (by simpa using heq_card)
                  (fun i ↦ hconv i.1) fun K hKcard ↦ by
                    let K₀ : Finset ι := K.image Subtype.val
                    obtain ⟨y, hy, w, rfl⟩ := hJ K₀ (Finset.card_image_le.trans hKcard)
                    refine ⟨intToEuclidean w, Set.mem_iInter₂.mpr fun j hjK ↦ ?_, w, rfl⟩
                    exact Set.mem_iInter₂.mp hy j.1 (Finset.mem_image_of_mem _ hjK)
                refine ⟨intToEuclidean z, Set.mem_iInter₂.mpr fun j hjJ₀ ↦ ?_, z, rfl⟩
                exact Set.mem_iInter.mp hx ⟨j, hjJ₀⟩
            obtain ⟨_, hx, z, rfl⟩ := hJ₀_wit
            refine ⟨intToEuclidean z, Set.mem_iInter₂.mpr fun i hiJ' ↦ ?_, z, rfl⟩
            dsimp [C']
            split_ifs with heqi
            · exact ⟨Set.mem_iInter₂.mp hx i₀ (Finset.mem_insert_self _ _),
                Set.mem_iInter₂.mp hx i₁.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
            · exact Set.mem_iInter₂.mp hx i.1 (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiJ')))
          · let J₀ : Finset ι := J'.image Subtype.val
            obtain ⟨_, hx, z, rfl⟩ := hJ J₀ (Finset.card_image_le.trans hJ'card)
            refine ⟨intToEuclidean z, Set.mem_iInter₂.mpr fun i hiJ' ↦ ?_, z, rfl⟩
            have hne_i₁ : i ≠ i₁ := fun heq ↦ hi₁ (heq ▸ hiJ')
            dsimp [C']
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_i₁]
            exact Set.mem_iInter₂.mp hx i.1 (Finset.mem_image_of_mem _ hiJ')
        obtain ⟨_, hx', z, rfl⟩ := ih hcard' hconv' hJ'
        refine ⟨intToEuclidean z, Set.mem_iInter.mpr fun i ↦ ?_, z, rfl⟩
        by_cases hi₀ : i = i₀
        · subst hi₀
          have h1 := Set.mem_iInter.mp hx' i₁
          dsimp [C'] at h1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
          exact h1.1
        · have h1 := Set.mem_iInter.mp hx' ⟨i, hi₀⟩
          dsimp [C'] at h1
          split_ifs at h1 with heqi
          · have hveq : i = i₁.1 := congrArg Subtype.val heqi
            exact hveq ▸ h1.2
          · exact h1

/-- **Doignon's theorem**: if `C : ι → Set (EuclideanSpace ℝ (Fin d))` is a finite family of
convex sets such that every subfamily of cardinality at most `2 ^ d` contains a lattice point in
`Set.range (intToEuclidean (d := d))`, then the total intersection `⋂ i, C i` contains a lattice
point in `Set.range (intToEuclidean (d := d))`. -/
theorem doignon_theorem {d : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ i, Convex ℝ (C i))
    (hJ : ∀ J : Finset ι, #J ≤ 2 ^ d →
      ((⋂ i ∈ J, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty) :
    ((⋂ i, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty :=
  let _ : Fintype ι := Fintype.ofFinite ι
  doignon_theorem_of_card (Fintype.card ι) rfl hconv hJ

/-- **Doignon's theorem** (exact-size version): if `2 ^ d ≤ Fintype.card ι` and every subfamily
of exact cardinality `2 ^ d` of convex sets `C i` in `EuclideanSpace ℝ (Fin d)` contains a lattice
point in `Set.range (intToEuclidean (d := d))`, then `⋂ i, C i` contains a lattice point in
`Set.range (intToEuclidean (d := d))`. -/
theorem doignon_theorem_eq {d : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Set (EuclideanSpace ℝ (Fin d))} (hcard : 2 ^ d ≤ Fintype.card ι)
    (hconv : ∀ i, Convex ℝ (C i))
    (hJ : ∀ J : Finset ι, #J = 2 ^ d →
      ((⋂ i ∈ J, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty) :
    ((⋂ i, C i) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
  classical
  refine doignon_theorem hconv fun K hKcard ↦ ?_
  obtain ⟨J, hKJ, -, hJcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ K) hKcard (by simpa using hcard)
  refine Set.Nonempty.mono (Set.inter_subset_inter_left _ ?_) (hJ J hJcard)
  exact Set.biInter_mono hKJ fun _ _ ↦ Set.Subset.rfl

/-- **Doignon's theorem** for a `Finset` of convex sets in `EuclideanSpace ℝ (Fin d)`: if every
subset `G ⊆ F` of cardinality at most `2 ^ d` has a lattice point in its intersection, then `⋂₀ F`
contains a lattice point. -/
theorem doignon_theorem_finset {d : ℕ} {F : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ X ∈ F, Convex ℝ X)
    (hG : ∀ G ⊆ F, #G ≤ 2 ^ d →
      ((⋂₀ (G : Set (Set (EuclideanSpace ℝ (Fin d))))) ∩
        Set.range (intToEuclidean (d := d))).Nonempty) :
    ((⋂₀ (F : Set (Set (EuclideanSpace ℝ (Fin d))))) ∩
      Set.range (intToEuclidean (d := d))).Nonempty := by
  classical
  have hres := doignon_theorem (d := d) (ι := F) (C := fun X : F ↦ X.1)
    (fun X ↦ hconv X.1 X.2) fun J hJcard ↦ by
      let G : Finset (Set (EuclideanSpace ℝ (Fin d))) := J.image Subtype.val
      have hGsub : G ⊆ F := Finset.image_subset_iff.mpr fun X _ ↦ X.2
      obtain ⟨x, hxG, z, rfl⟩ := hG G hGsub (Finset.card_image_le.trans hJcard)
      refine ⟨intToEuclidean z, Set.mem_iInter₂.mpr fun X hXJ ↦ ?_, z, rfl⟩
      exact Set.mem_sInter.mp hxG X.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hXJ))
  obtain ⟨x, hx, z, rfl⟩ := hres
  refine ⟨intToEuclidean z, Set.mem_sInter.mpr fun X hXF ↦ ?_, z, rfl⟩
  exact Set.mem_iInter.mp hx ⟨X, Finset.mem_coe.mp hXF⟩

/-! ### De Loera–La Haye–Oliveros–Roldán-Pensado's colorful Doignon theorem -/

private lemma exists_avoiding_bisectors {d : ℕ}
    (L : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ v₀ : EuclideanSpace ℝ (Fin d),
      ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ‖u - v₀‖ ≠ ‖v - v₀‖ := by
  classical
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (fun i : Fin d ↦ t ^ (i.1 + 1))
  let Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Polynomial ℝ := fun u v ↦
    Polynomial.C (‖u‖ ^ 2 - ‖v‖ ^ 2) +
      Polynomial.C (2 : ℝ) * ∑ i : Fin d, Polynomial.C (v i - u i) * Polynomial.X ^ (i.1 + 1)
  have hQ_ne : ∀ u v : EuclideanSpace ℝ (Fin d), u ≠ v → Q u v ≠ 0 := by
    intro u v huv hzero
    obtain ⟨i, hi⟩ : ∃ i : Fin d, u i ≠ v i := by by_contra! hall; exact huv (PiLp.ext hall)
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (i.1 + 1)) hzero
    rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero i.1), zero_add,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
    have hsum :
        (∑ j : Fin d, (Polynomial.C (v j - u j) * Polynomial.X ^ (j.1 + 1)).coeff (i.1 + 1)) =
          v i - u i := by
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro j _ hji
        have hne : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hji (Fin.ext (by omega))
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    rw [hsum] at hcoeff
    exact hi (sub_eq_zero.mp (mul_eq_zero.mp hcoeff |>.resolve_left (by norm_num))).symm
  have hQ_eval : ∀ (u v : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      (Q u v).eval t = ‖u - γ t‖ ^ 2 - ‖v - γ t‖ ^ 2 := by
    intro u v t
    have h1 := @norm_sub_sq_real (EuclideanSpace ℝ (Fin d)) _ _ u (γ t)
    have h2 := @norm_sub_sq_real (EuclideanSpace ℝ (Fin d)) _ _ v (γ t)
    have h3 : ⟪v - u, γ t⟫_ℝ = ∑ i : Fin d, (v i - u i) * t ^ (i.1 + 1) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, γ]; ring
    have h4 : ⟪v - u, γ t⟫_ℝ = ⟪v, γ t⟫_ℝ - ⟪u, γ t⟫_ℝ := inner_sub_left _ _ _
    have hev : (Q u v).eval t =
        (‖u‖ ^ 2 - ‖v‖ ^ 2) + 2 * ∑ i : Fin d, (v i - u i) * t ^ (i.1 + 1) := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    linarith
  let Bad : Finset ℝ :=
    (L ×ˢ L).biUnion fun p ↦ if p.1 ≠ p.2 then (Q p.1 p.2).roots.toFinset else ∅
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset Bad
  refine ⟨γ t₀, fun u hu v hv huv heq ↦ ?_⟩
  have hroot : (Q u v).IsRoot t₀ := by rw [Polynomial.IsRoot.def, hQ_eval, heq, sub_self]
  have hmem : t₀ ∈ (Q u v).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hQ_ne u v huv)).mpr hroot)
  exact ht₀ (Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]; exact hmem⟩)

private lemma colorful_doignon_euclid_pos {d : ℕ} (hd : 1 ≤ d)
    {I : Fin (2 ^ d) → Type*} [∀ k, Finite (I k)] [∀ k, Nonempty (I k)]
    {C : ∀ k, I k → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ k i, Convex ℝ (C k i))
    (hrainbow : ∀ sel : (∀ k, I k),
      ((⋂ k, C k (sel k)) ∩ Set.range (intToEuclidean (d := d))).Nonempty) :
    ∃ k : Fin (2 ^ d), ((⋂ i : I k, C k i) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
  classical
  let _ : ∀ k, Fintype (I k) := fun k ↦ Fintype.ofFinite (I k)
  choose y hy_mem hz_range using hrainbow
  choose z hz_eq using hz_range
  let p : (∀ k, I k) → EuclideanSpace ℝ (Fin d) := fun sel ↦ intToEuclidean (z sel)
  have hp_mem : ∀ (sel : ∀ k, I k) (k : Fin (2 ^ d)), p sel ∈ C k (sel k) := fun sel k ↦ by
    simpa [p, hz_eq sel] using Set.mem_iInter.mp (hy_mem sel) k
  let K : ∀ k : Fin (2 ^ d), I k → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k j ↦ convexHull ℝ (p '' {sel : ∀ k, I k | sel k = j})
  have hK_sub : ∀ k j, K k j ⊆ C k j := fun k j ↦
    convexHull_min (by rintro _ ⟨sel, rfl, rfl⟩; exact hp_mem sel k) (hconv k j)
  have hK_conv : ∀ k j, Convex ℝ (K k j) := fun _ _ ↦ convex_convexHull ℝ _
  have hp_K : ∀ (sel : ∀ k, I k) (k : Fin (2 ^ d)), p sel ∈ K k (sel k) :=
    fun sel k ↦ subset_convexHull ℝ _ ⟨sel, rfl, rfl⟩
  let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range p)
  have hK_sub_P : ∀ k j, K k j ⊆ P := fun k j ↦
    convexHull_mono (by rintro _ ⟨sel, _, rfl⟩; exact Set.mem_range_self sel)
  have hS_fin : (intToEuclidean (d := d) ⁻¹' P).Finite :=
    finite_intToEuclidean_preimage_of_isCompact ((Set.finite_range p).isCompact_convexHull ℝ)
  let L : Finset (EuclideanSpace ℝ (Fin d)) := hS_fin.toFinset.image intToEuclidean
  have hL_mem : ∀ x ∈ P ∩ Set.range (intToEuclidean (d := d)), x ∈ L := by
    rintro _ ⟨hxP, w, rfl⟩; exact Finset.mem_image_of_mem _ (hS_fin.mem_toFinset.mpr hxP)
  have hL_lat : ∀ x ∈ L, x ∈ Set.range (intToEuclidean (d := d)) := fun x hx ↦ by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨w, rfl⟩
  obtain ⟨v₀, hv₀⟩ := exists_avoiding_bisectors L
  have hpow_ge : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd
  have hNontriv : Nontrivial (Fin (2 ^ d)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  let M : Fin (2 ^ d) → (∀ k, I k) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun c g ↦ ⋂ k ∈ Finset.univ.erase c, K k (g k)
  have hM_sub_P : ∀ c g, M c g ⊆ P := fun c g ↦ by
    obtain ⟨k₀, hk₀c⟩ := exists_ne c
    exact (Set.biInter_subset_of_mem (Finset.mem_erase.mpr ⟨hk₀c, Finset.mem_univ k₀⟩)).trans
      (hK_sub_P k₀ (g k₀))
  let ML : Fin (2 ^ d) → (∀ k, I k) → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun c g ↦ L.filter fun x ↦ x ∈ M c g
  have hML_ne : ∀ c g, (ML c g).Nonempty := fun c g ↦ ⟨p g, Finset.mem_filter.mpr
    ⟨hL_mem (p g) ⟨subset_convexHull ℝ _ (Set.mem_range_self g), z g, rfl⟩,
      Set.mem_iInter₂.mpr fun k _ ↦ hp_K g k⟩⟩
  choose x hx_mem hx_min using fun cg : Fin (2 ^ d) × (∀ k, I k) ↦
    (ML cg.1 cg.2).exists_min_image (fun w ↦ ‖w - v₀‖) (hML_ne cg.1 cg.2)
  obtain ⟨⟨c, g⟩, -, hcg_max⟩ := (Finset.univ : Finset (Fin (2 ^ d) × (∀ k, I k))).exists_max_image
    (fun cg ↦ ‖x cg - v₀‖) Finset.univ_nonempty
  let xstar := x (c, g)
  let R := ‖xstar - v₀‖
  have hxstar_L : xstar ∈ L := (Finset.mem_filter.mp (hx_mem (c, g))).1
  have hxstar_lat : xstar ∈ Set.range (intToEuclidean (d := d)) := hL_lat xstar hxstar_L
  have hxstar_M : xstar ∈ M c g := (Finset.mem_filter.mp (hx_mem (c, g))).2
  refine ⟨c, xstar, Set.mem_iInter.mpr fun b ↦ hK_sub c b ?_, hxstar_lat⟩
  let g_b : ∀ k, I k := fun k ↦ if h : k = c then h ▸ b else g k
  let F : Option (Fin (2 ^ d)) → Set (EuclideanSpace ℝ (Fin d))
    | none => Metric.closedBall v₀ R
    | some k => K k (g_b k)
  have hF_conv : ∀ o, Convex ℝ (F o) := by
    rintro (_ | k)
    · exact convex_closedBall v₀ R
    · exact hK_conv k (g_b k)
  have hF_J : ∀ J : Finset (Option (Fin (2 ^ d))), #J ≤ 2 ^ d →
      ((⋂ o ∈ J, F o) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
    intro J hJcard
    have hlt : #J < #(Finset.univ : Finset (Option (Fin (2 ^ d)))) := by
      simpa using Nat.lt_succ_of_le hJcard
    obtain ⟨o₀, -, ho₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hJsub : J ⊆ Finset.univ.erase o₀ :=
      fun o ho ↦ Finset.mem_erase.mpr ⟨fun h ↦ ho₀ (h ▸ ho), Finset.mem_univ o⟩
    refine Set.Nonempty.mono (Set.inter_subset_inter_left _
      (Set.biInter_mono hJsub fun _ _ ↦ Set.Subset.rfl)) ?_
    cases o₀ with
    | none =>
      refine ⟨p g_b, Set.mem_iInter₂.mpr ?_, z g_b, rfl⟩
      rintro (_ | k) ho
      · exact absurd rfl (Finset.mem_erase.mp ho).1
      · exact hp_K g_b k
    | some k₀ =>
      by_cases hk₀c : k₀ = c
      · subst hk₀c
        refine ⟨xstar, Set.mem_iInter₂.mpr ?_, hxstar_lat⟩
        rintro (_ | k) ho
        · simp [F, R, Metric.mem_closedBall, dist_eq_norm]
        · have hkc : k ≠ k₀ := fun h ↦ (Finset.mem_erase.mp ho).1 (congrArg some h)
          have hgb : g_b k = g k := dite_eq_right_iff.mpr fun h ↦ absurd h hkc
          simpa only [F, hgb] using
            Set.mem_iInter₂.mp hxstar_M k (Finset.mem_erase.mpr ⟨hkc, Finset.mem_univ k⟩)
      · refine ⟨x (k₀, g_b), Set.mem_iInter₂.mpr ?_,
          hL_lat _ (Finset.mem_filter.mp (hx_mem (k₀, g_b))).1⟩
        rintro (_ | k) ho
        · simpa only [F, Metric.mem_closedBall, dist_eq_norm] using
            hcg_max (k₀, g_b) (Finset.mem_univ _)
        · have hkk₀ : k ≠ k₀ := fun h ↦ (Finset.mem_erase.mp ho).1 (congrArg some h)
          exact Set.mem_iInter₂.mp (Finset.mem_filter.mp (hx_mem (k₀, g_b))).2 k
            (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ k⟩)
  obtain ⟨w, hw_inter, hw_lat⟩ := doignon_theorem hF_conv hF_J
  have hw_all : ∀ o, w ∈ F o := Set.mem_iInter.mp hw_inter
  have hw_ball : ‖w - v₀‖ ≤ R := by
    simpa [F, Metric.mem_closedBall, dist_eq_norm] using hw_all none
  have hw_B : w ∈ K c b := by
    have hgb_c : g_b c = b := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
    simpa [F, hgb_c] using hw_all (some c)
  have hw_M : w ∈ M c g := Set.mem_iInter₂.mpr fun k hk ↦ by
    have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
    have hgb_k : g_b k = g k := dite_eq_right_iff.mpr fun h ↦ absurd h hkc
    simpa [F, hgb_k] using hw_all (some k)
  have hw_L : w ∈ L := hL_mem w ⟨hM_sub_P c g hw_M, hw_lat⟩
  have hw_ge : R ≤ ‖w - v₀‖ := hx_min (c, g) w (Finset.mem_filter.mpr ⟨hw_L, hw_M⟩)
  have hw_eq : w = xstar := by
    by_contra hne
    exact hv₀ w hw_L xstar hxstar_L hne (le_antisymm hw_ball hw_ge)
  rwa [← hw_eq]

/-- **De Loera–La Haye–Oliveros–Roldán-Pensado colorful Doignon theorem**: given `2 ^ d` finite
families `(C k i)_{i : I k}` of convex subsets of `EuclideanSpace ℝ (Fin d)`, if every rainbow
selection `sel : ∀ k, I k` has a common integer lattice point in
`Set.range (intToEuclidean (d := d))`, then some color class `k` has a common integer lattice
point across all its sets `⋂ i : I k, C k i`. -/
theorem colorful_doignon {d : ℕ} {I : Fin (2 ^ d) → Type*} [∀ k, Finite (I k)]
    {C : ∀ k, I k → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ k i, Convex ℝ (C k i))
    (hrainbow : ∀ sel : (∀ k, I k),
      ((⋂ k, C k (sel k)) ∩ Set.range (intToEuclidean (d := d))).Nonempty) :
    ∃ k : Fin (2 ^ d), ((⋂ i : I k, C k i) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
  by_cases hemp : ∃ k : Fin (2 ^ d), IsEmpty (I k)
  · obtain ⟨k, hk⟩ := hemp
    refine ⟨k, intToEuclidean 0, Set.mem_iInter.mpr fun i ↦ hk.elim i, 0, rfl⟩
  · push Not at hemp
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine ⟨0, 0, Set.mem_iInter.mpr fun i ↦ ?_, 0, map_zero _⟩
      let sel : ∀ k : Fin (2 ^ 0), I k :=
        fun k ↦ (show k = 0 from Fin.ext (by omega)) ▸ i
      obtain ⟨y, hy, _⟩ := hrainbow sel
      have hy0 : y = 0 := Subsingleton.elim y 0
      have hmem : y ∈ C 0 (sel 0) := Set.mem_iInter.mp hy 0
      change y ∈ C 0 i at hmem
      exact hy0 ▸ hmem
    · exact colorful_doignon_euclid_pos hd_pos hconv hrainbow

/-- **Colorful Doignon theorem** for `Finset` color classes in `EuclideanSpace ℝ (Fin d)`. -/
theorem colorful_doignon_finset {d : ℕ}
    {F : Fin (2 ^ d) → Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hconv : ∀ k, ∀ X ∈ F k, Convex ℝ X)
    (hrainbow : ∀ sel : Fin (2 ^ d) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ k, sel k ∈ F k) →
      ((⋂ k, sel k) ∩ Set.range (intToEuclidean (d := d))).Nonempty) :
    ∃ k : Fin (2 ^ d),
      ((⋂₀ (F k : Set (Set (EuclideanSpace ℝ (Fin d))))) ∩
        Set.range (intToEuclidean (d := d))).Nonempty := by
  let I : Fin (2 ^ d) → Type _ := fun k ↦ ↥(F k : Set (Set (EuclideanSpace ℝ (Fin d))))
  let C : ∀ k, I k → Set (EuclideanSpace ℝ (Fin d)) := fun _ X ↦ X.1
  obtain ⟨k, x, hx, z, rfl⟩ := colorful_doignon (I := I) (C := C)
    (fun k X ↦ hconv k X.1 X.2)
    (fun sel ↦ hrainbow (fun k ↦ (sel k).1) (fun k ↦ (sel k).2))
  refine ⟨k, intToEuclidean z, Set.mem_sInter.mpr fun X hX ↦ ?_, z, rfl⟩
  exact Set.mem_iInter.mp hx ⟨X, hX⟩

/-- **Colorful Doignon theorem** for any affine lattice image
`fun z ↦ x + e (intToEuclidean z)` in `EuclideanSpace ℝ (Fin d)`, where `x` is a basepoint and
`e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)` is a continuous linear
equivalence. -/
theorem colorful_doignon_affine {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {I : Fin (2 ^ d) → Type*} [∀ k, Finite (I k)]
    {C : ∀ k, I k → Set (EuclideanSpace ℝ (Fin d))} (hconv : ∀ k i, Convex ℝ (C k i))
    (hrainbow : ∀ sel : (∀ k, I k),
      ((⋂ k, C k (sel k)) ∩
        Set.range (fun z : Fin d → ℤ ↦ x + e (intToEuclidean z))).Nonempty) :
    ∃ k : Fin (2 ^ d),
      ((⋂ i : I k, C k i) ∩
        Set.range (fun z : Fin d → ℤ ↦ x + e (intToEuclidean z))).Nonempty := by
  let C' : ∀ k, I k → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k i ↦ e.symm.toLinearMap '' ((-x) +ᵥ C k i)
  have hconv' : ∀ k i, Convex ℝ (C' k i) := fun k i ↦
    ((hconv k i).vadd (-x)).linear_image e.symm.toLinearMap
  have hrainbow' : ∀ sel : (∀ k, I k),
      ((⋂ k, C' k (sel k)) ∩ Set.range (intToEuclidean (d := d))).Nonempty := by
    intro sel
    obtain ⟨y, hy, z, hzy⟩ := hrainbow sel
    refine ⟨intToEuclidean z, Set.mem_iInter.mpr fun k ↦ ?_, z, rfl⟩
    refine ⟨-x + y, ⟨y, Set.mem_iInter.mp hy k, rfl⟩, ?_⟩
    have hyx : -x + y = e (intToEuclidean z) := by
      dsimp only at hzy
      rw [← hzy, neg_add_cancel_left]
    change e.symm (-x + y) = intToEuclidean z
    rw [hyx, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨k, w, hw, z, rfl⟩ := colorful_doignon hconv' hrainbow'
  refine ⟨k, x + e (intToEuclidean z), Set.mem_iInter.mpr fun i ↦ ?_, z, rfl⟩
  obtain ⟨u, ⟨y, hy, rfl⟩, hu⟩ := Set.mem_iInter.mp hw i
  have hu' : e.symm (-x + y) = intToEuclidean z := hu
  have heq : x + e (intToEuclidean z) = y := by
    rw [← hu', ContinuousLinearEquiv.apply_symm_apply, add_neg_cancel_left]
  rwa [heq]

/-! ### Positive nontrivial planar witnesses and planar sharpness -/

private lemma isLinearMap_fin_two (c₁ c₂ : ℝ) :
    IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₁ * x 0 + c₂ * x 1) where
  map_add x y := by simp only [PiLp.add_apply]; ring
  map_smul r x := by simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma convex_linear_le_fin_two (c₁ c₂ b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | c₁ * x 0 + c₂ * x 1 ≤ b} :=
  convex_halfSpace_le (isLinearMap_fin_two c₁ c₂) b

private lemma convex_linear_ge_fin_two (c₁ c₂ b : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | b ≤ c₁ * x 0 + c₂ * x 1} :=
  convex_halfSpace_ge (isLinearMap_fin_two c₁ c₂) b

/-- Positive `[Nontrivial]` `d = 2` witness for `Convex.doignon_theorem`: five pairwise distinct
halfspaces in `EuclideanSpace ℝ (Fin 2)` whose every `4`-element subfamily contains a lattice point
and whose total intersection is nontrivial and contains lattice points. -/
theorem exists_five_convex_inter_nontrivial_lattice_fin_two :
    ∃ C : Fin 5 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Convex ℝ (C i)) ∧
      Pairwise (fun i j ↦ C i ≠ C j) ∧
      (∀ J : Finset (Fin 5), #J ≤ 4 →
        ((⋂ i ∈ J, C i) ∩ Set.range (intToEuclidean (d := 2))).Nonempty) ∧
      Nontrivial ↥(⋂ i, C i) ∧
      ((⋂ i, C i) ∩ Set.range (intToEuclidean (d := 2))).Nonempty := by
  let C : Fin 5 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => {x | 0 ≤ 1 * x 0 + 0 * x 1}
    | 1 => {x | 1 * x 0 + 0 * x 1 ≤ 1}
    | 2 => {x | 0 ≤ 0 * x 0 + 1 * x 1}
    | 3 => {x | 0 * x 0 + 1 * x 1 ≤ 1}
    | 4 => {x | 1 * x 0 + 1 * x 1 ≤ 3 / 2}
  have hconv : ∀ i : Fin 5, Convex ℝ (C i) := fun i ↦ by
    fin_cases i
    · exact convex_linear_ge_fin_two 1 0 0
    · exact convex_linear_le_fin_two 1 0 1
    · exact convex_linear_ge_fin_two 0 1 0
    · exact convex_linear_le_fin_two 0 1 1
    · exact convex_linear_le_fin_two 1 1 (3 / 2)
  have hp0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ i, C i := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    fin_cases i <;> simp [C]; norm_num
  let z1 : Fin 2 → ℤ := ![1, 0]
  have hp1 : intToEuclidean z1 ∈ ⋂ i, C i := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    fin_cases i <;> simp [C, z1]; norm_num
  have hJ : ∀ J : Finset (Fin 5), #J ≤ 4 →
      ((⋂ i ∈ J, C i) ∩ Set.range (intToEuclidean (d := 2))).Nonempty := fun _ _ ↦
    ⟨0, Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hp0 i, 0, map_zero _⟩
  let w : Fin 5 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![-1, 0]
    | 1 => WithLp.toLp 2 ![3 / 2, 0]
    | 2 => WithLp.toLp 2 ![0, -1]
    | 3 => WithLp.toLp 2 ![0, 3 / 2]
    | 4 => WithLp.toLp 2 ![1, 1]
  have hw_sep : ∀ i j : Fin 5, w i ∈ C j ↔ j ≠ i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [w, C] <;> norm_num
  have hpair : Pairwise (fun i j ↦ C i ≠ C j) := fun i j hij heq ↦ by
    have hmem : w i ∈ C j := (hw_sep i j).mpr hij.symm
    rw [← heq] at hmem
    exact ((hw_sep i i).mp hmem) rfl
  have hne_pts : (⟨0, hp0⟩ : ↥(⋂ i, C i)) ≠ ⟨intToEuclidean z1, hp1⟩ := fun heq ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = intToEuclidean z1 0 :=
      congrArg (fun v : ↥(⋂ i, C i) ↦ v.1 0) heq
    simp [z1] at h0
  exact ⟨C, hconv, hpair, hJ, ⟨⟨_, hp0⟩, ⟨_, hp1⟩, hne_pts⟩,
    doignon_theorem hconv fun J hJc ↦ hJ J (by simpa using hJc)⟩

/-- Positive `[Nontrivial]` `d = 2` witness for `Convex.colorful_doignon`: four color classes
indexed by `Fin 4`, each consisting of two distinct halfspaces in `EuclideanSpace ℝ (Fin 2)`,
satisfying the rainbow lattice-intersection hypothesis and admitting a nontrivial color intersection
with a lattice point. -/
theorem exists_colorful_doignon_nontrivial_fin_two :
    ∃ C : Fin 4 → Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ k i, Convex ℝ (C k i)) ∧
      (∀ k : Fin 4, C k 0 ≠ C k 1) ∧
      (∀ sel : Fin 4 → Fin 2,
        ((⋂ k, C k (sel k)) ∩ Set.range (intToEuclidean (d := 2))).Nonempty) ∧
      ∃ k : Fin 4,
        Nontrivial ↥(⋂ i : Fin 2, C k i) ∧
        ((⋂ i : Fin 2, C k i) ∩ Set.range (intToEuclidean (d := 2))).Nonempty := by
  let C : Fin 4 → Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun k i ↦
    if i = 0 then {x | 0 ≤ 1 * x 0 + (k : ℝ) * x 1} else {x | 1 * x 0 + 0 * x 1 ≤ (k : ℝ) + 1}
  have hconv : ∀ k i, Convex ℝ (C k i) := fun k i ↦ by
    dsimp [C]
    split_ifs
    · exact convex_linear_ge_fin_two 1 (k : ℝ) 0
    · exact convex_linear_le_fin_two 1 0 ((k : ℝ) + 1)
  have hne : ∀ k : Fin 4, C k 0 ≠ C k 1 := fun k heq ↦ by
    have hmem := congrArg (fun S ↦ WithLp.toLp 2 ![(-1 : ℝ), 0] ∈ S) heq
    dsimp [C] at hmem
    norm_num at hmem
    linarith [Nat.cast_nonneg (α := ℝ) k.1]
  have hrainbow : ∀ sel : Fin 4 → Fin 2,
      ((⋂ k, C k (sel k)) ∩ Set.range (intToEuclidean (d := 2))).Nonempty := fun sel ↦ by
    refine ⟨0, Set.mem_iInter.mpr fun k ↦ ?_, 0, map_zero _⟩
    dsimp [C]
    split_ifs
    · simp
    · simp only [Set.mem_ofPred_eq, PiLp.zero_apply, mul_zero, add_zero]
      positivity
  obtain ⟨k, x, hx, z, rfl⟩ := colorful_doignon (d := 2) hconv hrainbow
  have hp0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ i : Fin 2, C k i :=
    Set.mem_iInter.mpr fun i ↦ by
      dsimp [C]; split_ifs
      · simp
      · simp only [Set.mem_ofPred_eq, PiLp.zero_apply, mul_zero, add_zero]; positivity
  let z1 : Fin 2 → ℤ := ![1, 0]
  have hp1 : intToEuclidean z1 ∈ ⋂ i : Fin 2, C k i :=
    Set.mem_iInter.mpr fun i ↦ by
      dsimp [C]; split_ifs
      · simp [z1]
      · simp only [Set.mem_ofPred_eq, intToEuclidean_apply, z1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]
        linarith [Nat.cast_nonneg (α := ℝ) k.1]
  have hne_pts : (⟨0, hp0⟩ : ↥(⋂ i : Fin 2, C k i)) ≠ ⟨intToEuclidean z1, hp1⟩ := fun heq ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = intToEuclidean z1 0 :=
      congrArg (fun v : ↥(⋂ i : Fin 2, C k i) ↦ v.1 0) heq
    simp [z1] at h0
  exact ⟨C, hconv, hne, hrainbow, k, ⟨⟨_, hp0⟩, ⟨_, hp1⟩, hne_pts⟩,
    ⟨intToEuclidean z, hx, z, rfl⟩⟩

/-- **Planar sharpness of Doignon's theorem** (`d = 2`, `2 ^ 2 = 4`): the four triangles obtained
by taking the convex hulls of the four 3-element subsets of the unit square vertices
`{(0, 0), (1, 0), (0, 1), (1, 1)}` satisfy that every 3 triangles contain a common lattice point
in `ℤ²`, and all four triangles intersect in `ℝ²` at `(1/2, 1/2)`, yet their total intersection
contains no integer lattice point. -/
theorem exists_three_inter_lattice_and_empty_four_fin_two :
    ∃ C : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, Convex ℝ (C i)) ∧
      (∀ J : Finset (Fin 4), #J ≤ 3 →
        ((⋂ i ∈ J, C i) ∩ Set.range (intToEuclidean (d := 2))).Nonempty) ∧
      (⋂ i, C i).Nonempty ∧
      ((⋂ i, C i) ∩ Set.range (intToEuclidean (d := 2)) = ∅) := by
  let vz : Fin 4 → Fin 2 → ℤ := fun m j ↦ if j = 0 then (m.1 % 2 : ℤ) else (m.1 / 2 : ℤ)
  let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun m ↦ intToEuclidean (vz m)
  let C : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ convexHull ℝ (v '' {m : Fin 4 | m ≠ i})
  have hv_coords :
      v 0 0 = 0 ∧ v 0 1 = 0 ∧ v 1 0 = 1 ∧ v 1 1 = 0 ∧
      v 2 0 = 0 ∧ v 2 1 = 1 ∧ v 3 0 = 1 ∧ v 3 1 = 1 := by simp [v, vz]
  have hC0 : C 0 ⊆ {x | 1 ≤ 1 * x 0 + 1 * x 1} := convexHull_min
    (by rintro _ ⟨m, hm, rfl⟩; fin_cases m <;> simp [hv_coords] at hm ⊢)
    (convex_linear_ge_fin_two 1 1 1)
  have hC1 : C 1 ⊆ {x | 0 ≤ (-1) * x 0 + 1 * x 1} := convexHull_min
    (by rintro _ ⟨m, hm, rfl⟩; fin_cases m <;> simp [hv_coords] at hm ⊢)
    (convex_linear_ge_fin_two (-1) 1 0)
  have hC2 : C 2 ⊆ {x | 0 ≤ 1 * x 0 + (-1) * x 1} := convexHull_min
    (by rintro _ ⟨m, hm, rfl⟩; fin_cases m <;> simp [hv_coords] at hm ⊢)
    (convex_linear_ge_fin_two 1 (-1) 0)
  have hC3 : C 3 ⊆ {x | 1 * x 0 + 1 * x 1 ≤ 1} := convexHull_min
    (by rintro _ ⟨m, hm, rfl⟩; fin_cases m <;> simp [hv_coords] at hm ⊢)
    (convex_linear_le_fin_two 1 1 1)
  let p05 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hp05_03 : p05 = (1 / 2 : ℝ) • v 1 + (1 / 2 : ℝ) • v 2 := by
    ext j; fin_cases j <;> simp [p05, hv_coords]
  have hp05_12 : p05 = (1 / 2 : ℝ) • v 0 + (1 / 2 : ℝ) • v 3 := by
    ext j; fin_cases j <;> simp [p05, hv_coords]
  have hv_mem : ∀ i m : Fin 4, m ≠ i → v m ∈ C i := fun i m hm ↦
    subset_convexHull ℝ (v '' {k : Fin 4 | k ≠ i}) ⟨m, hm, rfl⟩
  have hmid : ∀ {i a b : Fin 4}, a ≠ i → b ≠ i →
      (1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b ∈ C i := fun ha hb ↦
    (convex_convexHull ℝ _).segment_subset (hv_mem _ _ ha) (hv_mem _ _ hb)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmem_p05 : p05 ∈ ⋂ i, C i := Set.mem_iInter.mpr fun i ↦ by
    fin_cases i
    · rw [hp05_03]; exact hmid (by decide) (by decide)
    · rw [hp05_12]; exact hmid (by decide) (by decide)
    · rw [hp05_12]; exact hmid (by decide) (by decide)
    · rw [hp05_03]; exact hmid (by decide) (by decide)
  refine ⟨C, fun _ ↦ convex_convexHull ℝ _, fun J hJcard ↦ ?_, ⟨p05, hmem_p05⟩, ?_⟩
  · have hlt : #J < #(Finset.univ : Finset (Fin 4)) := by simpa using Nat.lt_succ_of_le hJcard
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨v m, Set.mem_iInter₂.mpr fun i hiJ ↦ hv_mem i m (fun h ↦ hm (h ▸ hiJ)), vz m, rfl⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨hx, z, rfl⟩
    have h0 : 1 ≤ 1 * (z 0 : ℝ) + 1 * (z 1 : ℝ) := hC0 (Set.mem_iInter.mp hx 0)
    have h1 : 0 ≤ (-1) * (z 0 : ℝ) + 1 * (z 1 : ℝ) := hC1 (Set.mem_iInter.mp hx 1)
    have h2 : 0 ≤ 1 * (z 0 : ℝ) + (-1) * (z 1 : ℝ) := hC2 (Set.mem_iInter.mp hx 2)
    have h3 : 1 * (z 0 : ℝ) + 1 * (z 1 : ℝ) ≤ 1 := hC3 (Set.mem_iInter.mp hx 3)
    have h2z_int : 2 * z 0 = 1 := by exact_mod_cast (by linarith : 2 * (z 0 : ℝ) = 1)
    omega

end Convex
