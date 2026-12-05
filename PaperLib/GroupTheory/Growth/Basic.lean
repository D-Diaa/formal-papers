module

public import PaperLib.GroupTheory.Amenable.Growth
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Asymptotic Growth Equivalence, Spherical Growth Series, and Group Growth Regimes

Asymptotic growth dominance (`Group.GrowthLe`) and growth equivalence (`Group.GrowthEquiv`) on
`ℕ → ℕ`, combinatorial word spheres (`Group.wordSphereFinset`) and spherical word growth
(`Group.sphericalGrowth`), spherical and ball ordinary formal power series in `PowerSeries ℤ`
(`Group.sphericalGrowthSeries`, `Group.ballGrowthSeries`), and the three canonical growth regimes
for finitely generated groups: polynomial growth (`Group.HasPolynomialGrowth`), intermediate growth
(`Group.HasIntermediateGrowth`), and exponential growth (`Group.HasExponentialGrowth`).

## Main declarations

* `Group.GrowthLe`, `Group.GrowthEquiv`, `Group.growthEquivSetoid`: asymptotic growth dominance and
  equivalence on `ℕ → ℕ`, algebraic closure, and polynomial/exponential archetypes.
* `Group.prodGenFinset`, `Group.growthEquiv_wordGrowth_of_closure_eq_top`,
  `Group.growthEquiv_wordGrowth_prodGenFinset`: generator and direct-product invariance.
* `Group.wordSphereFinset`, `Group.sphericalGrowth`, `Group.sphericalGrowthSeries`,
  `Group.ballGrowthSeries`, `Group.one_sub_X_mul_ballGrowthSeries`: spherical growth, geodesic
  submultiplicativity, finiteness criterion, and $(1 - X) B_S(X) = \Sigma_S(X)$ in `PowerSeries ℤ`.
* `Group.HasPolynomialGrowth`, `Group.HasIntermediateGrowth`, `Group.HasExponentialGrowth`,
  `Group.one_lt_growthRate_iff_growthEquiv_two_pow`, `Group.growth_trichotomy`: Fekete bridge,
  permanence properties, growth trichotomy, and `[Nontrivial]` separation witnesses.
-/

public section

open Filter
open scoped Pointwise Topology

namespace Group

/-! ### Asymptotic Growth Dominance and Growth Equivalence -/

section GrowthEquivalence

/-- Asymptotic growth dominance $f \preceq g$ on `ℕ → ℕ`: `∃ C ≥ 1, ∀ n ≥ 1, f n ≤ C * g (C * n)` -/
def GrowthLe (f g : ℕ → ℕ) : Prop := ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * g (C * n)

/-- Definitional unfolding of `Group.GrowthLe`. -/
theorem growthLe_def (f g : ℕ → ℕ) :
    GrowthLe f g = ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * g (C * n) := by rfl

@[simp, grind =] theorem growthLe_iff {f g : ℕ → ℕ} :
    GrowthLe f g ↔ ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * g (C * n) := by rfl

/-- Asymptotic growth equivalence $f \sim g$ on `ℕ → ℕ`: `GrowthLe f g ∧ GrowthLe g f`. -/
def GrowthEquiv (f g : ℕ → ℕ) : Prop := GrowthLe f g ∧ GrowthLe g f

/-- Definitional unfolding of `Group.GrowthEquiv`. -/
theorem growthEquiv_def (f g : ℕ → ℕ) : GrowthEquiv f g = (GrowthLe f g ∧ GrowthLe g f) := by rfl

@[simp, grind =] theorem growthEquiv_iff {f g : ℕ → ℕ} :
    GrowthEquiv f g ↔ GrowthLe f g ∧ GrowthLe g f := by rfl

/-- Pointwise dominance for `1 ≤ n` implies `Group.GrowthLe`. -/
theorem GrowthLe.of_le {f g : ℕ → ℕ} (h : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) : GrowthLe f g :=
  ⟨1, le_rfl, fun n hn ↦ by simpa only [one_mul] using h n hn⟩

/-- Reflexivity of `Group.GrowthLe`. -/
theorem GrowthLe.refl (f : ℕ → ℕ) : GrowthLe f f := GrowthLe.of_le fun _ _ ↦ le_rfl

/-- Transitivity of `Group.GrowthLe`. -/
theorem GrowthLe.trans {f g h : ℕ → ℕ} (hfg : GrowthLe f g) (hgh : GrowthLe g h) :
    GrowthLe f h := by
  obtain ⟨C₁, hC₁, hf⟩ := hfg; obtain ⟨C₂, hC₂, hg⟩ := hgh
  refine ⟨C₁ * C₂, Nat.mul_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  calc f n ≤ C₁ * g (C₁ * n) := hf n hn
    _ ≤ C₁ * (C₂ * h (C₂ * (C₁ * n))) := Nat.mul_le_mul_left C₁ (hg (C₁ * n) (Nat.mul_pos hC₁ hn))
    _ = C₁ * C₂ * h (C₁ * C₂ * n) := by rw [← mul_assoc, ← mul_assoc C₂ C₁ n, mul_comm C₂ C₁]

/-- Pointwise addition preserves `Group.GrowthLe` when the target sequences are monotone. -/
theorem GrowthLe.add {f₁ f₂ g₁ g₂ : ℕ → ℕ} (h₁ : GrowthLe f₁ g₁) (h₂ : GrowthLe f₂ g₂)
    (hg₁ : Monotone g₁) (hg₂ : Monotone g₂) :
    GrowthLe (fun n ↦ f₁ n + f₂ n) (fun n ↦ g₁ n + g₂ n) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := h₁; obtain ⟨C₂, hC₂, hf₂⟩ := h₂
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left C₁ C₂), fun n hn ↦ ?_⟩
  have hm₁ := hg₁ (Nat.mul_le_mul_right n (le_max_left C₁ C₂))
  have hm₂ := hg₂ (Nat.mul_le_mul_right n (le_max_right C₁ C₂))
  calc f₁ n + f₂ n ≤ C₁ * g₁ (C₁ * n) + C₂ * g₂ (C₂ * n) := Nat.add_le_add (hf₁ n hn) (hf₂ n hn)
    _ ≤ max C₁ C₂ * g₁ (max C₁ C₂ * n) + max C₁ C₂ * g₂ (max C₁ C₂ * n) :=
      Nat.add_le_add (Nat.mul_le_mul (le_max_left C₁ C₂) hm₁)
        (Nat.mul_le_mul (le_max_right C₁ C₂) hm₂)
    _ = max C₁ C₂ * (g₁ (max C₁ C₂ * n) + g₂ (max C₁ C₂ * n)) := (Nat.mul_add _ _ _).symm

/-- Pointwise multiplication preserves `Group.GrowthLe` when the target sequences are monotone. -/
theorem GrowthLe.mul {f₁ f₂ g₁ g₂ : ℕ → ℕ} (h₁ : GrowthLe f₁ g₁) (h₂ : GrowthLe f₂ g₂)
    (hg₁ : Monotone g₁) (hg₂ : Monotone g₂) :
    GrowthLe (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := h₁; obtain ⟨C₂, hC₂, hf₂⟩ := h₂
  refine ⟨C₁ * C₂, Nat.mul_pos hC₁ hC₂, fun n hn ↦ ?_⟩
  have hm₁ := hg₁ (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right C₁ hC₂))
  have hm₂ := hg₂ (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left C₂ hC₁))
  calc f₁ n * f₂ n ≤ (C₁ * g₁ (C₁ * n)) * (C₂ * g₂ (C₂ * n)) := Nat.mul_le_mul (hf₁ n hn) (hf₂ n hn)
    _ = (C₁ * C₂) * (g₁ (C₁ * n) * g₂ (C₂ * n)) := by ring
    _ ≤ (C₁ * C₂) * (g₁ (C₁ * C₂ * n) * g₂ (C₁ * C₂ * n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hm₁ hm₂)

/-- Scaling by `k : ℕ` preserves `Group.GrowthLe` into any monotone sequence `g`. -/
theorem GrowthLe.const_mul {f g : ℕ → ℕ} (k : ℕ) (hfg : GrowthLe f g) (hg : Monotone g) :
    GrowthLe (fun n ↦ k * f n) g := by
  obtain ⟨C, hC, hf⟩ := hfg; let C' : ℕ := max k 1 * C
  refine ⟨C', Nat.mul_pos (le_max_right k 1) hC, fun n hn ↦ ?_⟩
  have hsub := Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left C (le_max_right k 1))
  calc k * f n ≤ (k * C) * g (C * n) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k (hf n hn)
    _ ≤ C' * g (C' * n) := Nat.mul_le_mul (Nat.mul_le_mul_right C (le_max_left k 1)) (hg hsub)

/-- Reflexivity of `Group.GrowthEquiv`. -/
theorem GrowthEquiv.refl (f : ℕ → ℕ) : GrowthEquiv f f := ⟨GrowthLe.refl f, GrowthLe.refl f⟩

/-- Symmetry of `Group.GrowthEquiv`. -/
theorem GrowthEquiv.symm {f g : ℕ → ℕ} (h : GrowthEquiv f g) : GrowthEquiv g f := ⟨h.2, h.1⟩

/-- Transitivity of `Group.GrowthEquiv`. -/
theorem GrowthEquiv.trans {f g h : ℕ → ℕ} (hfg : GrowthEquiv f g) (hgh : GrowthEquiv g h) :
    GrowthEquiv f h := ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- `Group.GrowthEquiv` forms a `Setoid` on `ℕ → ℕ`. -/
def growthEquivSetoid : Setoid (ℕ → ℕ) :=
  ⟨GrowthEquiv, GrowthEquiv.refl, GrowthEquiv.symm, GrowthEquiv.trans⟩

@[simp] theorem growthEquivSetoid_r : growthEquivSetoid.r = GrowthEquiv := by rfl

/-- Pointwise addition preserves `Group.GrowthEquiv` on monotone sequences. -/
theorem GrowthEquiv.add {f₁ f₂ g₁ g₂ : ℕ → ℕ} (h₁ : GrowthEquiv f₁ g₁) (h₂ : GrowthEquiv f₂ g₂)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (hg₁ : Monotone g₁) (hg₂ : Monotone g₂) :
    GrowthEquiv (fun n ↦ f₁ n + f₂ n) (fun n ↦ g₁ n + g₂ n) :=
  ⟨h₁.1.add h₂.1 hg₁ hg₂, h₁.2.add h₂.2 hf₁ hf₂⟩

/-- Pointwise multiplication preserves `Group.GrowthEquiv` on monotone sequences. -/
theorem GrowthEquiv.mul {f₁ f₂ g₁ g₂ : ℕ → ℕ} (h₁ : GrowthEquiv f₁ g₁) (h₂ : GrowthEquiv f₂ g₂)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (hg₁ : Monotone g₁) (hg₂ : Monotone g₂) :
    GrowthEquiv (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) :=
  ⟨h₁.1.mul h₂.1 hg₁ hg₂, h₁.2.mul h₂.2 hf₁ hf₂⟩

/-- When `f 0 ≤ g 0`, `Group.GrowthLe f g` is equivalent to a uniform bound across all `n : ℕ`. -/
theorem growthLe_iff_forall_nat_of_le_zero {f g : ℕ → ℕ} (h0 : f 0 ≤ g 0) :
    GrowthLe f g ↔ ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, f n ≤ C * g (C * n) := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n ↦ ?_⟩, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n _ ↦ h n⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Nat.mul_zero] using h0.trans (Nat.le_mul_of_pos_left (g 0) hC)
  · exact h n hn

/-- For monotone `g` with `1 ≤ g 0`, `GrowthLe f g` is equivalent to a uniform bound on `ℕ`. -/
theorem growthLe_iff_forall_nat {f g : ℕ → ℕ} (hmono : Monotone g) (hg0 : 1 ≤ g 0) :
    GrowthLe f g ↔ ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, f n ≤ C * g (C * n) := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ?_, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n _ ↦ h n⟩⟩
  let C' : ℕ := max C (f 0); refine ⟨C', hC.trans (le_max_left C (f 0)), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (le_max_right C (f 0)).trans
      (by simpa only [Nat.mul_zero] using Nat.le_mul_of_pos_right C' hg0)
  · exact (h n hn).trans (Nat.mul_le_mul (le_max_left C (f 0))
      (hmono (Nat.mul_le_mul_right n (le_max_left C (f 0)))))

/-- For monotone `g` with `1 ≤ g 1`, `GrowthLe f g` is equivalent to an affine-slack bound. -/
theorem growthLe_iff_affine {f g : ℕ → ℕ} (hmono : Monotone g) (hg1 : 1 ≤ g 1) :
    GrowthLe f g ↔ ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * g (C * n + C) + C := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n hn ↦ ((h n hn).trans
      (Nat.mul_le_mul_left C (hmono (Nat.le_add_right _ C)))).trans (Nat.le_add_right _ C)⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨2 * C, by omega, fun n hn ↦ ?_⟩⟩
  have hg_pos : 1 ≤ g (2 * C * n) := hg1.trans (hmono (by nlinarith))
  calc f n ≤ C * g (C * n + C) + C := h n hn
    _ ≤ C * g (2 * C * n) + C * 1 :=
      Nat.add_le_add (Nat.mul_le_mul_left C (hmono (by nlinarith))) (Nat.mul_one C).symm.le
    _ ≤ C * g (2 * C * n) + C * g (2 * C * n) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left C hg_pos) _
    _ = 2 * C * g (2 * C * n) := by ring

/-! ### Polynomial and Exponential Growth Archetypes -/
/-- Shifted polynomial archetype: `(n + 1) ^ d` is growth-equivalent to `n ^ d`. -/
theorem growthEquiv_add_one_pow (d : ℕ) : GrowthEquiv (fun n ↦ (n + 1) ^ d) (fun n ↦ n ^ d) :=
  ⟨⟨2, by decide, fun _ _ ↦ (Nat.pow_le_pow_left (by omega) d).trans
      (Nat.le_mul_of_pos_left _ (by decide))⟩,
    GrowthLe.of_le fun _ _ ↦ Nat.pow_le_pow_left (by omega) d⟩

/-- Odd-box polynomial archetype: `(2 * n + 1) ^ d` is growth-equivalent to `n ^ d`. -/
theorem growthEquiv_two_mul_add_one_pow (d : ℕ) :
    GrowthEquiv (fun n ↦ (2 * n + 1) ^ d) (fun n ↦ n ^ d) :=
  ⟨⟨3, by decide, fun _ _ ↦ (Nat.pow_le_pow_left (by omega) d).trans
      (Nat.le_mul_of_pos_left _ (by decide))⟩,
    GrowthLe.of_le fun _ _ ↦ Nat.pow_le_pow_left (by omega) d⟩

/-- Polynomial dominance `f n ≼ n ^ d` is equivalent to `f n ≤ C * n ^ d` for `1 ≤ n`. -/
theorem growthLe_pow_iff_exists_const_mul {f : ℕ → ℕ} {d : ℕ} :
    GrowthLe f (fun n ↦ n ^ d) ↔ ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ C * n ^ d :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨C * C ^ d, Nat.mul_pos hC (Nat.pow_pos hC), fun n hn ↦
      (h n hn).trans_eq (by dsimp only; rw [mul_pow, ← mul_assoc])⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n hn ↦ (h n hn).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n hC) d))⟩⟩

/-- Polynomial powers satisfy `GrowthLe (n ↦ n ^ d₁) (n ↦ n ^ d₂)` iff `d₁ ≤ d₂`. -/
theorem growthLe_pow_iff {d₁ d₂ : ℕ} : GrowthLe (fun n ↦ n ^ d₁) (fun n ↦ n ^ d₂) ↔ d₁ ≤ d₂ := by
  refine ⟨fun ⟨C, _, h⟩ ↦ ?_, fun hd ↦ GrowthLe.of_le fun n hn ↦ Nat.pow_le_pow_right hn hd⟩
  by_contra! hlt
  let n : ℕ := C * C ^ d₂ + 1; have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hle : n ^ d₂ * n ≤ n ^ d₂ * (C * C ^ d₂) := calc
    n ^ d₂ * n = n ^ (d₂ + 1) := (pow_succ n d₂).symm
    _ ≤ n ^ d₁ := Nat.pow_le_pow_right hn1 hlt
    _ ≤ C * (C * n) ^ d₂ := h n hn1
    _ = n ^ d₂ * (C * C ^ d₂) := by rw [mul_pow, ← mul_assoc, mul_comm]
  exact absurd (Nat.le_of_mul_le_mul_left hle (Nat.pow_pos hn1)) (by omega)

/-- Polynomial growth functions `n ↦ n ^ d₁` and `n ↦ n ^ d₂` are growth-equivalent iff
`d₁ = d₂`. -/
@[simp high] theorem growthEquiv_pow_iff {d₁ d₂ : ℕ} :
    GrowthEquiv (fun n ↦ n ^ d₁) (fun n ↦ n ^ d₂) ↔ d₁ = d₂ := by
  rw [growthEquiv_iff, growthLe_pow_iff, growthLe_pow_iff, le_antisymm_iff]

private lemma growthLe_exp_of_two_le (a : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    GrowthLe (fun n ↦ a ^ n) (fun n ↦ b ^ n) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · exact ⟨1, le_rfl, fun n hn ↦ by simp [Nat.zero_pow hn]⟩
  · have hab : a ≤ b ^ a := a.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb a)
    exact ⟨a, ha_pos, fun n _ ↦ ((Nat.pow_le_pow_left hab n).trans_eq (pow_mul b a n).symm).trans
      (Nat.le_mul_of_pos_left _ ha_pos)⟩

/-- Exponential sequences `n ↦ a ^ n` and `n ↦ b ^ n` (`2 ≤ a`, `2 ≤ b`) are growth-equivalent. -/
theorem growthEquiv_exp {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    GrowthEquiv (fun n ↦ a ^ n) (fun n ↦ b ^ n) :=
  ⟨growthLe_exp_of_two_le a hb, growthLe_exp_of_two_le b ha⟩

/-- Every polynomial `n ↦ n ^ d` is growth-dominated by `n ↦ b ^ n` for `2 ≤ b`. -/
theorem growthLe_pow_exp (d : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    GrowthLe (fun n ↦ n ^ d) (fun n ↦ b ^ n) := by
  let C : ℕ := max d 1; refine ⟨C, le_max_right d 1, fun n _ ↦ ?_⟩
  calc n ^ d ≤ (2 ^ n) ^ d := Nat.pow_le_pow_left n.lt_two_pow_self.le d
    _ = 2 ^ (d * n) := by rw [← pow_mul, mul_comm]
    _ ≤ b ^ (d * n) := Nat.pow_le_pow_left hb (d * n)
    _ ≤ b ^ (C * n) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n (le_max_left d 1))
    _ ≤ C * b ^ (C * n) := Nat.le_mul_of_pos_left _ (le_max_right d 1)

/-- No exponential sequence `n ↦ b ^ n` (`2 ≤ b`) is growth-dominated by `n ↦ n ^ d`. -/
theorem not_growthLe_exp_pow {b : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    ¬ GrowthLe (fun n ↦ b ^ n) (fun n ↦ n ^ d) := by
  rintro ⟨C, hC, h⟩
  let K : ℕ := C * C ^ d; let m : ℕ := K * (d + 1) ^ d
  have hm : 1 ≤ m := Nat.mul_pos (Nat.mul_pos hC (Nat.pow_pos hC)) (Nat.pow_pos (Nat.succ_pos d))
  let n : ℕ := (d + 1) * m; have hupper : b ^ n ≤ m * m ^ d := calc
    b ^ n ≤ C * (C * n) ^ d := h n (Nat.mul_pos (Nat.succ_pos d) hm)
    _ = K * ((d + 1) * m) ^ d := by dsimp only [K, n]; rw [mul_pow, ← mul_assoc]
    _ = m * m ^ d := by dsimp only [m]; rw [mul_pow, ← mul_assoc]
  have hlower : m * m ^ d < b ^ n := calc
    m * m ^ d < 2 ^ m * m ^ d := Nat.mul_lt_mul_of_pos_right m.lt_two_pow_self (Nat.pow_pos hm)
    _ ≤ 2 ^ m * (2 ^ m) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m.lt_two_pow_self.le d)
    _ = (2 ^ m) ^ (d + 1) := (pow_succ' (2 ^ m) d).symm
    _ = 2 ^ n := by rw [← pow_mul, mul_comm m (d + 1)]
    _ ≤ b ^ n := Nat.pow_le_pow_left hb n
  exact hlower.not_ge hupper

/-- No exponential sequence `n ↦ b ^ n` (`2 ≤ b`) is growth-equivalent to `n ↦ n ^ d`. -/
theorem not_growthEquiv_exp_pow {b : ℕ} (hb : 2 ≤ b) (d : ℕ) :
    ¬ GrowthEquiv (fun n ↦ b ^ n) (fun n ↦ n ^ d) := fun h ↦ not_growthLe_exp_pow hb d h.1

end GrowthEquivalence

/-! ### Generator Invariance and Direct-Product Word Growth -/

section GeneratorAndProductGrowth

variable {G : Type*} [Group G]

/-- The word-growth sequence `Group.wordGrowth S` is monotone on `ℕ`. -/
theorem monotone_wordGrowth (S : Finset G) : Monotone (wordGrowth S) :=
  fun _ _ h ↦ wordGrowth_mono h

/-- Elementary exponential upper bound $\gamma_S(n) \le \gamma_S(1)^n$ from submultiplicativity. -/
theorem wordGrowth_le_pow (S : Finset G) (n : ℕ) : wordGrowth S n ≤ wordGrowth S 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact (wordGrowth_add_le S n 1).trans ((Nat.mul_le_mul_right _ ih).trans_eq (pow_succ _ _).symm)

/-- Every finite subset `S : Finset G` has word growth dominated by `n ↦ 2 ^ n`. -/
theorem growthLe_wordGrowth_two_pow (S : Finset G) : GrowthLe (wordGrowth S) (fun n ↦ 2 ^ n) :=
  (GrowthLe.of_le fun n _ ↦ wordGrowth_le_pow S n).trans
    (growthLe_exp_of_two_le (wordGrowth S 1) (by decide))

/-- If `1 ≤ k` and $S' \subseteq \widetilde{S}^k$, `wordGrowth S'` is dominated by
`wordGrowth S`. -/
theorem growthLe_wordGrowth_of_subset_symmUnit_pow {S S' : Finset G} {k : ℕ} (hk : 1 ≤ k)
    (hsub : (S' : Set G) ⊆ symmUnit (S : Set G) ^ k) : GrowthLe (wordGrowth S') (wordGrowth S) :=
  ⟨k, hk, fun n _ ↦ (wordGrowth_le_of_subset_symmUnit_pow hsub n).trans
    (Nat.le_mul_of_pos_left _ hk)⟩

/-- If `S` generates `G`, `wordGrowth S` growth-dominates `wordGrowth S'` for every `S'`. -/
theorem growthLe_wordGrowth_of_closure_eq_top {S S' : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) : GrowthLe (wordGrowth S') (wordGrowth S) := by
  let k : ℕ := max (S'.sup (wordLength (S : Set G))) 1; have hk : 1 ≤ k := le_max_right _ _
  exact growthLe_wordGrowth_of_subset_symmUnit_pow hk fun b hb ↦
    mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top b)
      ((Finset.le_sup (f := wordLength (S : Set G)) (Finset.mem_coe.mp hb)).trans (le_max_left _ _))

/-- **Generator invariance of word-growth equivalence**: any two finite generating sets `S, S'` of
`G` have growth-equivalent word-growth functions. -/
theorem growthEquiv_wordGrowth_of_closure_eq_top {S S' : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hS' : Subgroup.closure (S' : Set G) = ⊤) :
    GrowthEquiv (wordGrowth S) (wordGrowth S') :=
  ⟨growthLe_wordGrowth_of_closure_eq_top hS', growthLe_wordGrowth_of_closure_eq_top hS⟩

/-- Group homomorphisms contract word growth up to `Group.GrowthLe`. -/
theorem growthLe_wordGrowth_image {Q : Type*} [Group Q] [DecidableEq Q] (f : G →* Q)
    (S : Finset G) : GrowthLe (wordGrowth (S.image f)) (wordGrowth S) :=
  GrowthLe.of_le fun n _ ↦ wordGrowth_image_le f S n

section DirectProduct

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] [DecidableEq G₁] [DecidableEq G₂]

/-- Cross generating finset $(S_1 \times \{1\}) \cup (\{1\} \times S_2)$ on `G₁ × G₂`. -/
def prodGenFinset (S₁ : Finset G₁) (S₂ : Finset G₂) : Finset (G₁ × G₂) :=
  S₁.image (fun g ↦ (g, 1)) ∪ S₂.image (fun h ↦ (1, h))

/-- Definitional unfolding of `Group.prodGenFinset`. -/
theorem prodGenFinset_def (S₁ : Finset G₁) (S₂ : Finset G₂) :
    prodGenFinset S₁ S₂ = S₁.image (fun g ↦ (g, 1)) ∪ S₂.image (fun h ↦ (1, h)) := by rfl

@[simp, grind =] theorem mem_prodGenFinset_iff {S₁ : Finset G₁} {S₂ : Finset G₂} {p : G₁ × G₂} :
    p ∈ prodGenFinset S₁ S₂ ↔ (p.1 ∈ S₁ ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 ∈ S₂) := by
  rcases p with ⟨g, h⟩
  simp only [prodGenFinset_def, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun hp ↦ hp.elim (fun ⟨_, hx, rfl, h1⟩ ↦ Or.inl ⟨hx, h1.symm⟩)
      (fun ⟨_, hy, g1, rfl⟩ ↦ Or.inr ⟨g1.symm, hy⟩),
    fun hp ↦ hp.elim (fun ⟨hg, h1⟩ ↦ Or.inl ⟨g, hg, rfl, h1.symm⟩)
      (fun ⟨g1, hh⟩ ↦ Or.inr ⟨h, hh, g1.symm, rfl⟩)⟩

/-- If `S₁` and `S₂` generate `G₁` and `G₂`, then `prodGenFinset S₁ S₂` generates `G₁ × G₂`. -/
theorem closure_prodGenFinset_eq_top {S₁ : Finset G₁} {S₂ : Finset G₂}
    (hS₁ : Subgroup.closure (S₁ : Set G₁) = ⊤) (hS₂ : Subgroup.closure (S₂ : Set G₂) = ⊤) :
    Subgroup.closure (prodGenFinset S₁ S₂ : Set (G₁ × G₂)) = ⊤ := by
  refine eq_top_iff.mpr fun ⟨g, h⟩ _ ↦ ?_
  have hinl : Subgroup.map (MonoidHom.inl G₁ G₂) (Subgroup.closure (S₁ : Set G₁)) ≤
      Subgroup.closure (prodGenFinset S₁ S₂ : Set (G₁ × G₂)) := by
    rw [MonoidHom.map_closure]; refine Subgroup.closure_mono ?_
    rintro _ ⟨x, hx, rfl⟩; exact Finset.mem_coe.mpr (mem_prodGenFinset_iff.mpr (Or.inl ⟨hx, rfl⟩))
  have hinr : Subgroup.map (MonoidHom.inr G₁ G₂) (Subgroup.closure (S₂ : Set G₂)) ≤
      Subgroup.closure (prodGenFinset S₁ S₂ : Set (G₁ × G₂)) := by
    rw [MonoidHom.map_closure]; refine Subgroup.closure_mono ?_
    rintro _ ⟨y, hy, rfl⟩; exact Finset.mem_coe.mpr (mem_prodGenFinset_iff.mpr (Or.inr ⟨rfl, hy⟩))
  simpa only [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] using
    Subgroup.mul_mem _ (hinl ⟨g, hS₁ ▸ Subgroup.mem_top g, rfl⟩)
      (hinr ⟨h, hS₂ ▸ Subgroup.mem_top h, rfl⟩)

private lemma map_mem_wordBall_of_mapsTo {H K : Type*} [Group H] [Group K]
    [DecidableEq H] [DecidableEq K] (f : H →* K) {A : Finset H} {B : Finset K}
    (hf : ∀ a ∈ A, f a ∈ symmUnitFinset B) : ∀ k : ℕ, ∀ x ∈ wordBall A k, f x ∈ wordBall B k
  | 0, _, hx => by rw [wordBall_zero, Finset.mem_singleton] at hx; subst hx; simp
  | k + 1, _, hx => by
    rw [wordBall_add, wordBall_one] at hx ⊢; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
    rw [map_mul]; refine Finset.mul_mem_mul (map_mem_wordBall_of_mapsTo f hf k u hu) ?_
    rcases mem_symmUnitFinset_iff.mp hv with hvA | hvinv | rfl
    · exact hf v hvA
    · have hmem := hf v⁻¹ hvinv
      rw [← Finset.mem_coe, coe_symmUnitFinset, ← inv_symmUnit, Set.mem_inv, ← coe_symmUnitFinset,
        Finset.mem_coe, ← map_inv]
      exact hmem
    · rw [map_one]; exact one_mem_symmUnitFinset B

/-- Upper bound $\gamma_{S_1 \times \{1\} \cup \{1\} \times S_2}(n) \le \gamma_{S_1}(n)
\gamma_{S_2}(n)$. -/
theorem wordGrowth_prodGenFinset_le (S₁ : Finset G₁) (S₂ : Finset G₂) (n : ℕ) :
    wordGrowth (prodGenFinset S₁ S₂) n ≤ wordGrowth S₁ n * wordGrowth S₂ n := by
  rw [← card_wordBall, ← card_wordBall, ← card_wordBall, ← Finset.card_product]
  refine Finset.card_le_card fun p hp ↦ Finset.mem_product.mpr ⟨?_, ?_⟩
  · refine map_mem_wordBall_of_mapsTo (MonoidHom.fst G₁ G₂) (fun x hx ↦ ?_) n p hp
    exact (mem_prodGenFinset_iff.mp hx).elim (fun h ↦ subset_symmUnitFinset S₁ h.1)
      (fun h ↦ by simp [h.1])
  · refine map_mem_wordBall_of_mapsTo (MonoidHom.snd G₁ G₂) (fun x hx ↦ ?_) n p hp
    exact (mem_prodGenFinset_iff.mp hx).elim (fun h ↦ by simp [h.2])
      (fun h ↦ subset_symmUnitFinset S₂ h.2)

/-- Lower bound $\gamma_{S_1}(n)\,\gamma_{S_2}(n) \le
\gamma_{S_1 \times \{1\} \cup \{1\} \times S_2}(2 n)$. -/
theorem mul_wordGrowth_le_wordGrowth_prodGenFinset_two_mul (S₁ : Finset G₁) (S₂ : Finset G₂)
    (n : ℕ) : wordGrowth S₁ n * wordGrowth S₂ n ≤ wordGrowth (prodGenFinset S₁ S₂) (2 * n) := by
  rw [← card_wordBall, ← card_wordBall, ← card_wordBall, ← Finset.card_product]
  refine Finset.card_le_card fun ⟨g, h⟩ hp ↦ ?_
  obtain ⟨hg, hh⟩ := Finset.mem_product.mp hp
  have hg' := map_mem_wordBall_of_mapsTo (B := prodGenFinset S₁ S₂) (MonoidHom.inl G₁ G₂)
    (fun a ha ↦ subset_symmUnitFinset _ (mem_prodGenFinset_iff.mpr (Or.inl ⟨ha, rfl⟩))) n g hg
  have hh' := map_mem_wordBall_of_mapsTo (B := prodGenFinset S₁ S₂) (MonoidHom.inr G₁ G₂)
    (fun b hb ↦ subset_symmUnitFinset _ (mem_prodGenFinset_iff.mpr (Or.inr ⟨rfl, hb⟩))) n h hh
  rw [two_mul, wordBall_add]
  simpa only [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] using
    Finset.mul_mem_mul hg' hh'

/-- Word growth over `prodGenFinset S₁ S₂` is growth-equivalent to
`n ↦ wordGrowth S₁ n * wordGrowth S₂ n`. -/
theorem growthEquiv_wordGrowth_prodGenFinset (S₁ : Finset G₁) (S₂ : Finset G₂) :
    GrowthEquiv (wordGrowth (prodGenFinset S₁ S₂)) (fun n ↦ wordGrowth S₁ n * wordGrowth S₂ n) :=
  ⟨GrowthLe.of_le fun n _ ↦ wordGrowth_prodGenFinset_le S₁ S₂ n,
    ⟨2, by decide, fun n _ ↦ (mul_wordGrowth_le_wordGrowth_prodGenFinset_two_mul S₁ S₂ n).trans
      (Nat.le_mul_of_pos_left _ (by decide))⟩⟩

end DirectProduct

end GeneratorAndProductGrowth

/-! ### Spherical Word Growth and Ordinary Power Series -/

section SphericalGrowth

variable {G : Type*} [Group G]

/-- Finite word sphere $\Sigma_S(n) = \{g \in B_S(n) : |g|_S = n\}$ of radius `n : ℕ`. -/
noncomputable def wordSphereFinset [DecidableEq G] (S : Finset G) (n : ℕ) : Finset G :=
  (wordBall S n).filter (fun g ↦ wordLength (S : Set G) g = n)

/-- Definitional unfolding of `Group.wordSphereFinset`. -/
theorem wordSphereFinset_def [DecidableEq G] (S : Finset G) (n : ℕ) :
    wordSphereFinset S n = (wordBall S n).filter (fun g ↦ wordLength (S : Set G) g = n) := by rfl

/-- Membership characterization for `Group.wordSphereFinset S n`: `g` belongs to the `n`-sphere
iff `g ∈ Subgroup.closure (S : Set G)` and `wordLength (S : Set G) g = n`. -/
@[simp, grind =] theorem mem_wordSphereFinset_iff [DecidableEq G] {S : Finset G} {n : ℕ} {g : G} :
    g ∈ wordSphereFinset S n ↔ g ∈ Subgroup.closure (S : Set G) ∧ wordLength (S : Set G) g = n := by
  rw [wordSphereFinset_def, Finset.mem_filter, mem_wordBall_iff]
  exact ⟨fun ⟨⟨hcl, _⟩, heq⟩ ↦ ⟨hcl, heq⟩, fun ⟨hcl, heq⟩ ↦ ⟨⟨hcl, heq.le⟩, heq⟩⟩

/-- The radius-`0` word sphere `Group.wordSphereFinset S 0` is `{1}`. -/
@[simp] theorem wordSphereFinset_zero [DecidableEq G] (S : Finset G) :
    wordSphereFinset S 0 = {1} := by
  ext g; rw [mem_wordSphereFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hcl, h0⟩ ↦ (wordLength_eq_zero_iff hcl).mp h0,
    fun hg ↦ hg ▸ ⟨Subgroup.one_mem _, wordLength_one _⟩⟩

/-- Spherical word-growth function $\sigma_S(n) = \lvert \{g \in \langle S \rangle : |g|_S = n\}
\rvert \in \mathbb{N}$. -/
noncomputable def sphericalGrowth (S : Finset G) (n : ℕ) : ℕ :=
  Nat.card ↥{g : G | g ∈ Subgroup.closure (S : Set G) ∧ wordLength (S : Set G) g = n}

/-- Definitional unfolding of `Group.sphericalGrowth`. -/
theorem sphericalGrowth_def (S : Finset G) (n : ℕ) : sphericalGrowth S n =
      Nat.card ↥{g : G | g ∈ Subgroup.closure (S : Set G) ∧ wordLength (S : Set G) g = n} := by
  rfl

/-- The cardinality of `Group.wordSphereFinset S n` equals `Group.sphericalGrowth S n`. -/
@[simp, grind =] theorem card_wordSphereFinset [DecidableEq G] (S : Finset G) (n : ℕ) :
    (wordSphereFinset S n).card = sphericalGrowth S n := by
  have hcoe : ((wordSphereFinset S n : Finset G) : Set G) =
      {g : G | g ∈ Subgroup.closure (S : Set G) ∧ wordLength (S : Set G) g = n} := by
    ext g; simp [mem_wordSphereFinset_iff]
  rw [sphericalGrowth_def, ← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The spherical word growth at radius `0` is `1`. -/
@[simp, grind =] theorem sphericalGrowth_zero (S : Finset G) : sphericalGrowth S 0 = 1 := by
  classical rw [← card_wordSphereFinset, wordSphereFinset_zero, Finset.card_singleton]

/-- Radial partition $\gamma_S(n) = \sum_{k = 0}^n \sigma_S(k)$. -/
theorem wordGrowth_eq_sum_sphericalGrowth (S : Finset G) (n : ℕ) :
    wordGrowth S n = ∑ k ∈ Finset.range (n + 1), sphericalGrowth S k := by
  classical
  have hpart : wordBall S n = (Finset.range (n + 1)).biUnion (wordSphereFinset S) := by
    ext g; simp only [mem_wordBall_iff, Finset.mem_biUnion, Finset.mem_range,
      mem_wordSphereFinset_iff, Nat.lt_succ_iff]
    exact ⟨fun ⟨hcl, hle⟩ ↦ ⟨wordLength (S : Set G) g, hle, hcl, rfl⟩,
      fun ⟨_, hkn, hcl, rfl⟩ ↦ ⟨hcl, hkn⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) (wordSphereFinset S) := by
    intro i _ j _ hij; change Disjoint (wordSphereFinset S i) (wordSphereFinset S j)
    rw [Finset.disjoint_left]; exact fun _ hgi hgj ↦
      hij ((mem_wordSphereFinset_iff.mp hgi).2.symm.trans (mem_wordSphereFinset_iff.mp hgj).2)
  rw [← card_wordBall, hpart, Finset.card_biUnion hdisj]; simp only [card_wordSphereFinset]

/-- Step recurrence $\gamma_S(n + 1) = \gamma_S(n) + \sigma_S(n + 1)$. -/
theorem wordGrowth_succ (S : Finset G) (n : ℕ) :
    wordGrowth S (n + 1) = wordGrowth S n + sphericalGrowth S (n + 1) := by
  rw [wordGrowth_eq_sum_sphericalGrowth S (n + 1), Finset.sum_range_succ,
    ← wordGrowth_eq_sum_sphericalGrowth S n]

/-- First-difference identity $\sigma_S(n + 1) = \gamma_S(n + 1) - \gamma_S(n)$. -/
theorem sphericalGrowth_succ_eq_sub (S : Finset G) (n : ℕ) :
    sphericalGrowth S (n + 1) = wordGrowth S (n + 1) - wordGrowth S n := by
  rw [wordGrowth_succ, Nat.add_sub_cancel_left]

/-- Spherical growth is bounded above by cumulative ball growth: $\sigma_S(n) \le \gamma_S(n)$. -/
theorem sphericalGrowth_le_wordGrowth (S : Finset G) (n : ℕ) :
    sphericalGrowth S n ≤ wordGrowth S n := by
  cases n with
  | zero => simp
  | succ m => rw [wordGrowth_succ]; exact Nat.le_add_left _ _

/-- **Submultiplicativity of spherical growth**: $\sigma_S(m + n) \le \sigma_S(m)\,\sigma_S(n)$. -/
theorem sphericalGrowth_add_le (S : Finset G) (m n : ℕ) :
    sphericalGrowth S (m + n) ≤ sphericalGrowth S m * sphericalGrowth S n := by
  classical
  rw [← card_wordSphereFinset, ← card_wordSphereFinset, ← card_wordSphereFinset]
  have hsub : wordSphereFinset S (m + n) ⊆ wordSphereFinset S m * wordSphereFinset S n := by
    intro g hg; obtain ⟨hcl, hlen⟩ := mem_wordSphereFinset_iff.mp hg
    have hmon : g ∈ Submonoid.closure (symmUnit (S : Set G)) := by
      rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
    obtain ⟨w, hw, hw_len⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmon
    rw [← wordLength_def, hlen] at hw_len; let w₁ : List G := w.take m; let w₂ : List G := w.drop m
    have hw₁ : Monoid.IsWordOver (symmUnit (S : Set G)) w₁ w₁.prod :=
      ⟨fun a ha ↦ hw.1 a (List.mem_of_mem_take ha), rfl⟩
    have hw₂ : Monoid.IsWordOver (symmUnit (S : Set G)) w₂ w₂.prod :=
      ⟨fun a ha ↦ hw.1 a (List.mem_of_mem_drop ha), rfl⟩
    have hcl₁ : w₁.prod ∈ Subgroup.closure (S : Set G) := by
      rw [← SetLike.mem_coe, ← submonoid_closure_symmUnit_eq_subgroup_closure]
      exact hw₁.mem_closure
    have hcl₂ : w₂.prod ∈ Subgroup.closure (S : Set G) := by
      rw [← SetLike.mem_coe, ← submonoid_closure_symmUnit_eq_subgroup_closure]
      exact hw₂.mem_closure
    have hle₁ : wordLength (S : Set G) w₁.prod ≤ m := by
      rw [wordLength_def]; exact (Monoid.setWordLength_le_length hw₁).trans (by simp [w₁, hw_len])
    have hle₂ : wordLength (S : Set G) w₂.prod ≤ n := by
      rw [wordLength_def]; exact (Monoid.setWordLength_le_length hw₂).trans (by simp [w₂, hw_len])
    have hprod : w₁.prod * w₂.prod = g := by rw [← List.prod_append, List.take_append_drop, hw.2]
    have htri : m + n ≤ wordLength (S : Set G) w₁.prod + wordLength (S : Set G) w₂.prod := by
      simpa only [hprod, hlen] using wordLength_mul_le_of_mem_closure hcl₁ hcl₂
    exact Finset.mem_mul.mpr ⟨w₁.prod, mem_wordSphereFinset_iff.mpr ⟨hcl₁, by omega⟩,
      w₂.prod, mem_wordSphereFinset_iff.mpr ⟨hcl₂, by omega⟩, hprod⟩
  exact (Finset.card_le_card hsub).trans Finset.card_mul_le

/-- **Spherical finiteness criterion**: $\langle S \rangle$ is finite iff $\sigma_S(n) = 0$ for
some `n : ℕ`. -/
theorem finite_closure_iff_exists_sphericalGrowth_eq_zero {S : Finset G} :
    (Subgroup.closure (S : Set G) : Set G).Finite ↔ ∃ n : ℕ, sphericalGrowth S n = 0 := by
  classical
  refine ⟨fun hfin ↦ ⟨hfin.toFinset.sup (wordLength (S : Set G)) + 1, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  · rw [← card_wordSphereFinset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro g hg; obtain ⟨hcl, hlen⟩ := mem_wordSphereFinset_iff.mp hg
    have hle := Finset.le_sup (f := wordLength (S : Set G)) (hfin.mem_toFinset.mpr hcl); omega
  · refine (wordBall S n).finite_toSet.subset fun g hg ↦ ?_
    rw [Finset.mem_coe, mem_wordBall_iff]; refine ⟨hg, ?_⟩; by_contra! hgt
    let m : ℕ := wordLength (S : Set G) g; have hpos : 1 ≤ sphericalGrowth S m := by
      rw [← card_wordSphereFinset]
      exact Finset.card_pos.mpr ⟨g, mem_wordSphereFinset_iff.mpr ⟨hg, rfl⟩⟩
    have hm_eq : m = n + (m - n) := (Nat.add_sub_of_le hgt.le).symm
    have hzero : sphericalGrowth S m ≤ 0 := by
      simpa only [← hm_eq, hn, zero_mul] using sphericalGrowth_add_le S n (m - n)
    omega

/-- If $\langle S \rangle$ is infinite, $1 \le \sigma_S(n)$ for all `n : ℕ`. -/
theorem one_le_sphericalGrowth_of_infinite {S : Finset G}
    (hinf : (Subgroup.closure (S : Set G) : Set G).Infinite) (n : ℕ) : 1 ≤ sphericalGrowth S n := by
  by_contra! hlt
  exact hinf (finite_closure_iff_exists_sphericalGrowth_eq_zero.mpr ⟨n, Nat.lt_one_iff.mp hlt⟩)

/-- If $\langle S \rangle$ is infinite, $n + 1 \le \gamma_S(n)$ for all `n : ℕ`. -/
theorem add_one_le_wordGrowth_of_infinite {S : Finset G}
    (hinf : (Subgroup.closure (S : Set G) : Set G).Infinite) (n : ℕ) : n + 1 ≤ wordGrowth S n := by
  rw [wordGrowth_eq_sum_sphericalGrowth]
  exact (by simp : n + 1 = ∑ _k ∈ Finset.range (n + 1), 1).trans_le
    (Finset.sum_le_sum fun k _ ↦ one_le_sphericalGrowth_of_infinite hinf k)

/-- Spherical growth series $\Sigma_S(X) = \sum_{n \ge 0} \sigma_S(n) X^n \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def sphericalGrowthSeries (S : Finset G) : PowerSeries ℤ :=
  PowerSeries.mk (fun n ↦ (sphericalGrowth S n : ℤ))

/-- Definitional unfolding of `Group.sphericalGrowthSeries`. -/
theorem sphericalGrowthSeries_def (S : Finset G) :
    sphericalGrowthSeries S = PowerSeries.mk (fun n ↦ (sphericalGrowth S n : ℤ)) := by rfl

@[simp, grind =] theorem coeff_sphericalGrowthSeries (S : Finset G) (n : ℕ) :
    PowerSeries.coeff n (sphericalGrowthSeries S) = (sphericalGrowth S n : ℤ) := by
  simp [sphericalGrowthSeries_def]

/-- Cumulative ball growth series $B_S(X) = \sum_{n \ge 0} \gamma_S(n) X^n \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def ballGrowthSeries (S : Finset G) : PowerSeries ℤ :=
  PowerSeries.mk (fun n ↦ (wordGrowth S n : ℤ))

/-- Definitional unfolding of `Group.ballGrowthSeries`. -/
theorem ballGrowthSeries_def (S : Finset G) :
    ballGrowthSeries S = PowerSeries.mk (fun n ↦ (wordGrowth S n : ℤ)) := by rfl

@[simp, grind =] theorem coeff_ballGrowthSeries (S : Finset G) (n : ℕ) :
    PowerSeries.coeff n (ballGrowthSeries S) = (wordGrowth S n : ℤ) := by
  simp [ballGrowthSeries_def]

/-- **Growth power series identity**: $(1 - X) B_S(X) = \Sigma_S(X)$ in `PowerSeries ℤ`. -/
theorem one_sub_X_mul_ballGrowthSeries (S : Finset G) :
    (1 - PowerSeries.X) * ballGrowthSeries S = sphericalGrowthSeries S := by
  ext (_ | n)
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, coeff_ballGrowthSeries,
      coeff_sphericalGrowthSeries, wordGrowth_zero, sphericalGrowth_zero]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_ballGrowthSeries,
      coeff_ballGrowthSeries, coeff_sphericalGrowthSeries, wordGrowth_succ]
    push_cast; ring

end SphericalGrowth

/-! ### Group Growth Regimes, Fekete Equivalence, and Growth Trichotomy -/

section GrowthRegimes

/-- A group `G` has **polynomial word growth** if `G` is finitely generated and every finite
generating set `S : Finset G` has word growth dominated by `n ↦ n ^ d` for some `d : ℕ`. -/
class HasPolynomialGrowth (G : Type*) [Group G] : Prop extends Group.FG G where
  /-- Every finite generating set of `G` has word growth dominated by `n ↦ n ^ d`. -/
  exists_growthLe_pow :
    ∀ {S : Finset G}, Subgroup.closure (S : Set G) = ⊤ → ∃ d : ℕ, GrowthLe (wordGrowth S) (· ^ d)

/-- A group `G` has **exponential word growth** if `G` is finitely generated and every finite
generating set `S : Finset G` satisfies $1 < \omega(S)$. -/
class HasExponentialGrowth (G : Type*) [Group G] : Prop extends Group.FG G where
  /-- Every finite generating set of `G` has exponential growth rate strictly exceeding `1`. -/
  one_lt_growthRate : ∀ {S : Finset G}, Subgroup.closure (S : Set G) = ⊤ → 1 < growthRate S

/-- A group `G` has **intermediate word growth** if `G` has subexponential word growth and does not
have polynomial word growth. -/
class HasIntermediateGrowth (G : Type*) [Group G] : Prop extends HasSubexponentialGrowth G where
  /-- `G` does not have polynomial word growth. -/
  not_hasPolynomialGrowth : ¬ HasPolynomialGrowth G

/-- Definitional unfolding of `Group.HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_def (G : Type*) [Group G] :
    HasPolynomialGrowth G ↔ Group.FG G ∧ ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
      ∃ d : ℕ, GrowthLe (wordGrowth S) (fun n ↦ n ^ d) :=
  ⟨fun h ↦ ⟨h.toIsMulFG, fun _ hS ↦ h.exists_growthLe_pow hS⟩,
    fun ⟨hFG, h⟩ ↦ @HasPolynomialGrowth.mk G _ hFG fun {_} hS ↦ h _ hS⟩

/-- Definitional unfolding of `Group.HasExponentialGrowth`. -/
theorem hasExponentialGrowth_def (G : Type*) [Group G] : HasExponentialGrowth G ↔
      Group.FG G ∧ ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → 1 < growthRate S :=
  ⟨fun h ↦ ⟨h.toIsMulFG, fun _ hS ↦ h.one_lt_growthRate hS⟩,
    fun ⟨hFG, h⟩ ↦ @HasExponentialGrowth.mk G _ hFG fun {_} hS ↦ h _ hS⟩

/-- Definitional unfolding of `Group.HasIntermediateGrowth`. -/
theorem hasIntermediateGrowth_def (G : Type*) [Group G] :
    HasIntermediateGrowth G ↔ HasSubexponentialGrowth G ∧ ¬ HasPolynomialGrowth G :=
  ⟨fun h ↦ ⟨h.toHasSubexponentialGrowth, h.not_hasPolynomialGrowth⟩,
    fun ⟨hsub, hnot⟩ ↦ @HasIntermediateGrowth.mk G _ hsub hnot⟩

section RegimeCharacterizations

variable {G : Type*} [Group G]

@[simp, grind =] theorem hasPolynomialGrowth_iff :
    HasPolynomialGrowth G ↔ Group.FG G ∧ ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
      ∃ d : ℕ, GrowthLe (wordGrowth S) (fun n ↦ n ^ d) := hasPolynomialGrowth_def G

/-- `G` has polynomial growth iff some finite generating set `S` has polynomial upper growth. -/
theorem hasPolynomialGrowth_iff_exists :
    HasPolynomialGrowth G ↔ ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      ∃ d : ℕ, GrowthLe (wordGrowth S) (fun n ↦ n ^ d) := by
  rw [hasPolynomialGrowth_def]
  refine ⟨fun ⟨hFG, hall⟩ ↦ ?_, fun ⟨S, hS, d, hd⟩ ↦ ⟨Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩,
    fun _ _ ↦ ⟨d, (growthLe_wordGrowth_of_closure_eq_top hS).trans hd⟩⟩⟩
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG; exact ⟨S, hS, hall S hS⟩

/-- Explicit upper-bound characterization of `Group.HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_iff_exists_bound :
    HasPolynomialGrowth G ↔ ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      ∃ C d : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → wordGrowth S n ≤ C * n ^ d := by
  rw [hasPolynomialGrowth_iff_exists]; refine exists_congr fun S ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩; obtain ⟨C, hC, h⟩ := growthLe_pow_iff_exists_const_mul.mp hd
    exact ⟨C, d, hC, h⟩
  · rintro ⟨C, d, hC, h⟩; exact ⟨d, growthLe_pow_iff_exists_const_mul.mpr ⟨C, hC, h⟩⟩

@[simp, grind =] theorem hasExponentialGrowth_iff : HasExponentialGrowth G ↔
      Group.FG G ∧ ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → 1 < growthRate S :=
  hasExponentialGrowth_def G

/-- `G` has exponential word growth iff some finite generating set `S` satisfies $1 < \omega(S)$. -/
theorem hasExponentialGrowth_iff_exists : HasExponentialGrowth G ↔
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ 1 < growthRate S := by
  rw [hasExponentialGrowth_def]; refine ⟨fun ⟨hFG, hall⟩ ↦ ?_, fun ⟨S, hS, hlt⟩ ↦ ?_⟩
  · obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG; exact ⟨S, hS, hall S hS⟩
  · refine ⟨Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩, fun S' hS' ↦ ?_⟩
    rcases (one_le_growthRate S').eq_or_lt with heq | hlt'
    · exact absurd ((growthRate_eq_one_iff_of_closure_eq_top hS' hS).mp heq.symm) hlt.ne'
    · exact hlt'

@[simp, grind =] theorem hasIntermediateGrowth_iff :
    HasIntermediateGrowth G ↔ HasSubexponentialGrowth G ∧ ¬ HasPolynomialGrowth G :=
  hasIntermediateGrowth_def G

/-! ### Fekete Bridge Between Exponential Rate and `2 ^ n` Growth Equivalence -/

/-- **Fekete characterization of exponential growth dominance**: $1 < \omega(S)$ iff `n ↦ 2 ^ n` is
growth-dominated by `wordGrowth S`. -/
theorem one_lt_growthRate_iff_growthLe_two_pow {S : Finset G} :
    1 < growthRate S ↔ GrowthLe (fun n ↦ 2 ^ n) (wordGrowth S) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨C, hC, hbound⟩ ↦ ?_⟩
  · have hpow_le : ∀ k : ℕ, growthRate S ^ k ≤ (wordGrowth S k : ℝ) := fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · have hk_real : (0 : ℝ) < k := by exact_mod_cast hk_pos
        calc growthRate S ^ k = (growthRate S) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
          _ ≤ ((wordGrowth S k : ℝ) ^ (k : ℝ)⁻¹) ^ (k : ℝ) :=
            Real.rpow_le_rpow (zero_le_one.trans (one_le_growthRate S))
              (growthRate_le_rpow S hk_pos.ne') hk_real.le
          _ = (wordGrowth S k : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg (wordGrowth S k)),
              inv_mul_cancel₀ hk_real.ne', Real.rpow_one]
    obtain ⟨C, hC1, hC2⟩ := ((eventually_ge_atTop 1).and
      ((tendsto_pow_atTop_atTop_of_one_lt hlt).eventually (eventually_ge_atTop (2 : ℝ)))).exists
    refine ⟨C, hC1, fun n _ ↦ ?_⟩
    have hreal : ((2 ^ n : ℕ) : ℝ) ≤ (C * wordGrowth S (C * n) : ℕ) := by
      push_cast; have hC_ge1 : (1 : ℝ) ≤ C := by exact_mod_cast hC1
      calc (2 : ℝ) ^ n ≤ (growthRate S ^ C) ^ n := pow_le_pow_left₀ (by positivity) hC2 n
        _ = growthRate S ^ (C * n) := (pow_mul _ C n).symm
        _ ≤ 1 * (wordGrowth S (C * n) : ℝ) := by simpa only [one_mul] using hpow_le (C * n)
        _ ≤ (C : ℝ) * (wordGrowth S (C * n) : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge1 (Nat.cast_nonneg _)
    exact_mod_cast hreal
  · let K : ℕ := C * (C + 1); have hK_pos : 0 < K := Nat.mul_pos hC (Nat.succ_pos C)
    have hstep : ∀ m : ℕ, 1 ≤ m → 2 ^ m ≤ wordGrowth S (K * m) := fun m hm ↦ by
      have hC_pow : C ≤ (2 ^ C) ^ m :=
        C.lt_two_pow_self.le.trans (Nat.le_self_pow (Nat.ne_of_gt hm) (2 ^ C))
      have hmul : C * 2 ^ m ≤ C * wordGrowth S (K * m) := calc
        C * 2 ^ m ≤ (2 ^ C) ^ m * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hC_pow
        _ = 2 ^ ((C + 1) * m) := by rw [← pow_mul, ← pow_add, Nat.add_one_mul]
        _ ≤ C * wordGrowth S (C * ((C + 1) * m)) :=
          hbound ((C + 1) * m) (Nat.mul_pos (Nat.succ_pos C) hm)
        _ = C * wordGrowth S (K * m) := by rw [Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left hmul hC
    have hmul_tend : Tendsto (fun m : ℕ ↦ K * m) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ hxy ↦ Nat.mul_le_mul_left K hxy)
        fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hK_pos⟩
    have hsubseq := (tendsto_wordGrowth_rpow_inv S).comp hmul_tend
    have hK_real : (0 : ℝ) < K := by exact_mod_cast hK_pos
    have hge : (2 : ℝ) ^ (K : ℝ)⁻¹ ≤ growthRate S := by
      refine ge_of_tendsto hsubseq ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_real : (0 : ℝ) < m := by exact_mod_cast hm
      have hkm : ((K * m : ℕ) : ℝ) = (K : ℝ) * (m : ℝ) := Nat.cast_mul K m
      calc
        (2 : ℝ) ^ (K : ℝ)⁻¹ = (((2 ^ m : ℕ) : ℝ)) ^ ((K * m : ℕ) : ℝ)⁻¹ := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m,
            ← Real.rpow_mul (by positivity), hkm, mul_inv, mul_comm (K : ℝ)⁻¹,
            ← mul_assoc, mul_inv_cancel₀ hm_real.ne', one_mul]
        _ ≤ (wordGrowth S (K * m) : ℝ) ^ ((K * m : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hstep m hm) (by positivity)
    exact (Real.one_lt_rpow (by norm_num) (inv_pos.mpr hK_real)).trans_le hge

/-- **Fekete characterization of exponential growth equivalence**: $1 < \omega(S)$ iff
`wordGrowth S` is growth-equivalent to `n ↦ 2 ^ n`. -/
theorem one_lt_growthRate_iff_growthEquiv_two_pow {S : Finset G} :
    1 < growthRate S ↔ GrowthEquiv (wordGrowth S) (fun n ↦ 2 ^ n) :=
  ⟨fun h ↦ ⟨growthLe_wordGrowth_two_pow S, one_lt_growthRate_iff_growthLe_two_pow.mp h⟩,
    fun h ↦ one_lt_growthRate_iff_growthLe_two_pow.mpr h.2⟩

/-- Polynomial upper dominance `GrowthLe (wordGrowth S) (n ↦ n ^ d)` forces `growthRate S = 1`. -/
theorem growthRate_eq_one_of_growthLe_pow {S : Finset G} {d : ℕ}
    (hle : GrowthLe (wordGrowth S) (fun n ↦ n ^ d)) : growthRate S = 1 := by
  rcases (one_le_growthRate S).eq_or_lt with heq | hlt
  · exact heq.symm
  · exact absurd ((one_lt_growthRate_iff_growthLe_two_pow.mp hlt).trans hle)
      (not_growthLe_exp_pow (by decide : 2 ≤ 2) d)

/-- `G` has exponential word growth iff some finite generating set `S` has `wordGrowth S`
growth-equivalent to `n ↦ 2 ^ n`. -/
theorem hasExponentialGrowth_iff_growthEquiv_two_pow :
    HasExponentialGrowth G ↔ ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      GrowthEquiv (wordGrowth S) (fun n ↦ 2 ^ n) := by
  rw [hasExponentialGrowth_iff_exists]
  exact exists_congr fun S ↦ and_congr_right fun _ ↦ one_lt_growthRate_iff_growthEquiv_two_pow

/-! ### Growth Hierarchy, Trichotomy, Permanence, and Nontrivial Witnesses -/
/-- Every group of polynomial word growth has subexponential word growth. -/
instance (priority := 100) instHasSubexponentialGrowthOfHasPolynomialGrowth
    [HasPolynomialGrowth G] : HasSubexponentialGrowth G := by
  obtain ⟨S, hS, _, hd⟩ := hasPolynomialGrowth_iff_exists.mp ‹HasPolynomialGrowth G›
  exact hasSubexponentialGrowth_iff_exists.mpr ⟨S, hS, growthRate_eq_one_of_growthLe_pow hd⟩

/-- Subexponential word growth and exponential word growth are mutually exclusive. -/
theorem HasSubexponentialGrowth.not_hasExponentialGrowth [HasSubexponentialGrowth G] :
    ¬ HasExponentialGrowth G := fun hexp ↦ by
  obtain ⟨S, hS, hrate⟩ := hasSubexponentialGrowth_iff_exists.mp ‹HasSubexponentialGrowth G›
  exact (hexp.one_lt_growthRate hS).ne' hrate

/-- Polynomial word growth excludes exponential word growth. -/
theorem HasPolynomialGrowth.not_hasExponentialGrowth [HasPolynomialGrowth G] :
    ¬ HasExponentialGrowth G := HasSubexponentialGrowth.not_hasExponentialGrowth

/-- Polynomial word growth excludes intermediate word growth. -/
theorem HasPolynomialGrowth.not_hasIntermediateGrowth [h : HasPolynomialGrowth G] :
    ¬ HasIntermediateGrowth G := fun hint ↦ hint.not_hasPolynomialGrowth h

/-- Intermediate word growth excludes exponential word growth. -/
theorem HasIntermediateGrowth.not_hasExponentialGrowth [HasIntermediateGrowth G] :
    ¬ HasExponentialGrowth G := HasSubexponentialGrowth.not_hasExponentialGrowth

/-- Among finitely generated groups, subexponential growth is the exact negation of exponential
growth. -/
theorem hasSubexponentialGrowth_iff_not_hasExponentialGrowth [Group.FG G] :
    HasSubexponentialGrowth G ↔ ¬ HasExponentialGrowth G := by
  refine ⟨fun _ ↦ HasSubexponentialGrowth.not_hasExponentialGrowth, fun hnot ↦ ?_⟩
  rw [hasSubexponentialGrowth_iff]; refine ⟨‹Group.FG G›, fun S hS ↦ ?_⟩
  rcases (one_le_growthRate S).eq_or_lt with heq | hlt
  · exact heq.symm
  · exact absurd (hasExponentialGrowth_iff_exists.mpr ⟨S, hS, hlt⟩) hnot

end RegimeCharacterizations

/-- Subexponential growth rate `growthRate S = 1` is inherited downward under `Group.GrowthLe`. -/
theorem growthRate_eq_one_of_growthLe {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Finset G₁} {S₂ : Finset G₂} (hle : GrowthLe (wordGrowth S₁) (wordGrowth S₂))
    (h₂ : growthRate S₂ = 1) : growthRate S₁ = 1 := by
  rcases (one_le_growthRate S₁).eq_or_lt with heq | hlt
  · exact heq.symm
  · exact absurd h₂ (one_lt_growthRate_iff_growthLe_two_pow.mpr
      ((one_lt_growthRate_iff_growthLe_two_pow.mp hlt).trans hle)).ne'

/-- **Growth Trichotomy**: every finitely generated group has exclusively polynomial growth,
intermediate growth, or exponential growth. -/
theorem growth_trichotomy (G : Type*) [Group G] [Group.FG G] :
    (HasPolynomialGrowth G ∧ ¬ HasIntermediateGrowth G ∧ ¬ HasExponentialGrowth G) ∨
      (¬ HasPolynomialGrowth G ∧ HasIntermediateGrowth G ∧ ¬ HasExponentialGrowth G) ∨
      (¬ HasPolynomialGrowth G ∧ ¬ HasIntermediateGrowth G ∧ HasExponentialGrowth G) := by
  by_cases hexp : HasExponentialGrowth G
  · exact Or.inr (Or.inr ⟨fun h ↦ @HasPolynomialGrowth.not_hasExponentialGrowth G _ h hexp,
      fun h ↦ @HasIntermediateGrowth.not_hasExponentialGrowth G _ h hexp, hexp⟩)
  · have hsub : HasSubexponentialGrowth G :=
      hasSubexponentialGrowth_iff_not_hasExponentialGrowth.mpr hexp
    by_cases hpoly : HasPolynomialGrowth G
    · exact Or.inl ⟨hpoly, @HasPolynomialGrowth.not_hasIntermediateGrowth G _ hpoly, hexp⟩
    · exact Or.inr (Or.inl ⟨hpoly, hasIntermediateGrowth_iff.mpr ⟨hsub, hpoly⟩, hexp⟩)

/-- Surjective homomorphic images of groups of polynomial growth have polynomial growth. -/
theorem HasPolynomialGrowth.of_surjective {G Q : Type*} [Group G] [Group Q]
    [HasPolynomialGrowth G] (f : G →* Q) (hf : Function.Surjective f) : HasPolynomialGrowth Q := by
  classical
  obtain ⟨S, hS, d, hd⟩ := hasPolynomialGrowth_iff_exists.mp ‹HasPolynomialGrowth G›
  refine hasPolynomialGrowth_iff_exists.mpr
    ⟨S.image f, ?_, d, (growthLe_wordGrowth_image f S).trans hd⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]

/-- Quotients of groups of polynomial word growth by normal subgroups have polynomial growth. -/
instance instHasPolynomialGrowthQuotient {G : Type*} [Group G] [HasPolynomialGrowth G]
    (N : Subgroup G) [N.Normal] : HasPolynomialGrowth (G ⧸ N) :=
  HasPolynomialGrowth.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Polynomial word growth is invariant under multiplicative group isomorphism. -/
theorem hasPolynomialGrowth_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasPolynomialGrowth G ↔ HasPolynomialGrowth H :=
  ⟨fun _ ↦ HasPolynomialGrowth.of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ HasPolynomialGrowth.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Every finite group has polynomial word growth (of degree `0`). -/
instance (priority := 100) instHasPolynomialGrowthOfFinite {G : Type*} [Group G] [Finite G] :
    HasPolynomialGrowth G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; refine hasPolynomialGrowth_iff_exists_bound.mpr
    ⟨Finset.univ, by simp, Fintype.card G, 0, Fintype.card_pos, fun n _ ↦ ?_⟩
  rw [pow_zero, mul_one, ← card_wordBall]; exact Finset.card_le_univ _

/-- Direct products of groups of polynomial word growth have polynomial word growth. -/
instance instHasPolynomialGrowthProd {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [HasPolynomialGrowth G₁] [HasPolynomialGrowth G₂] : HasPolynomialGrowth (G₁ × G₂) := by
  classical
  obtain ⟨S₁, hS₁, d₁, hd₁⟩ := hasPolynomialGrowth_iff_exists.mp ‹HasPolynomialGrowth G₁›
  obtain ⟨S₂, hS₂, d₂, hd₂⟩ := hasPolynomialGrowth_iff_exists.mp ‹HasPolynomialGrowth G₂›
  refine hasPolynomialGrowth_iff_exists.mpr
    ⟨prodGenFinset S₁ S₂, closure_prodGenFinset_eq_top hS₁ hS₂, d₁ + d₂, ?_⟩
  have hmul : GrowthLe (fun n ↦ wordGrowth S₁ n * wordGrowth S₂ n) (fun n ↦ n ^ (d₁ + d₂)) := by
    simpa only [← pow_add] using GrowthLe.mul hd₁ hd₂
      (fun _ _ h ↦ Nat.pow_le_pow_left h d₁) (fun _ _ h ↦ Nat.pow_le_pow_left h d₂)
  exact (growthEquiv_wordGrowth_prodGenFinset S₁ S₂).1.trans hmul

private lemma hasPolynomialGrowth_multiplicative_int : HasPolynomialGrowth (Multiplicative ℤ) := by
  let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1}
  have hS : Subgroup.closure (S : Set (Multiplicative ℤ)) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (S : Set (Multiplicative ℤ)) :=
      Subgroup.subset_closure (by simp [S])
    simpa only [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] using
      Subgroup.zpow_mem _ h1 (Multiplicative.toAdd x)
  have hbd : ∀ n : ℕ, ∀ u ∈ wordBall S n, Multiplicative.toAdd u ∈ Set.Icc (-(n : ℤ)) n := by
    intro n; induction n with
    | zero => intro u hu; rw [wordBall_zero, Finset.mem_singleton] at hu; subst hu; simp
    | succ n ih =>
      intro _ hu; rw [wordBall_add, wordBall_one] at hu
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hu; obtain ⟨hx1, hx2⟩ := ih x hx
      have hy_bd : Multiplicative.toAdd y ∈ Set.Icc (-1 : ℤ) 1 := by
        rcases mem_symmUnitFinset_iff.mp hy with hmem | hinv | rfl
        · rw [Finset.mem_singleton] at hmem; subst hmem; simp
        · rw [Finset.mem_singleton, inv_eq_iff_eq_inv] at hinv; subst hinv; simp
        · simp
      obtain ⟨hy1, hy2⟩ := hy_bd; rw [toAdd_mul, Set.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
  have hgrowth : ∀ n : ℕ, wordGrowth S n ≤ 2 * n + 1 := fun n ↦ by
    let box := (Finset.Icc (-(n : ℤ)) n).map Multiplicative.ofAdd.toEmbedding
    have hsub : wordBall S n ⊆ box := fun u hu ↦
      Finset.mem_map.mpr ⟨Multiplicative.toAdd u, Finset.mem_Icc.mpr (hbd n u hu), ofAdd_toAdd u⟩
    rw [← card_wordBall]; refine (Finset.card_le_card hsub).trans_eq ?_
    simp only [box, Finset.card_map, Int.card_Icc]; omega
  exact hasPolynomialGrowth_iff_exists.mpr ⟨S, hS, 1,
    (GrowthLe.of_le fun n _ ↦ by simpa using hgrowth n).trans
      (by simpa using (growthEquiv_two_mul_add_one_pow 1).1)⟩

private lemma hasPolynomialGrowth_fin_multiplicative_int :
    ∀ d : ℕ, HasPolynomialGrowth (Fin d → Multiplicative ℤ)
  | 0 => inferInstance
  | d + 1 => by
    have : HasPolynomialGrowth (Multiplicative ℤ) := hasPolynomialGrowth_multiplicative_int
    have : HasPolynomialGrowth (Fin d → Multiplicative ℤ) :=
      hasPolynomialGrowth_fin_multiplicative_int d
    let e : (Fin (d + 1) → Multiplicative ℤ) ≃* Multiplicative ℤ × (Fin d → Multiplicative ℤ) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun p ↦ Fin.cons p.1 p.2,
        left_inv := fun f ↦ Fin.cons_self_tail f, right_inv := fun ⟨_, _⟩ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl }
    exact (hasPolynomialGrowth_congr e).mpr inferInstance

/-- Every finitely generated commutative group has polynomial word growth. -/
instance (priority := 100) instHasPolynomialGrowthOfIsMulCommutativeOfFG {G : Type*}
    [Group G] [IsMulCommutative G] [hFG : Group.FG G] : HasPolynomialGrowth G := by
  classical
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  let e : Fin S.card ≃ S := S.equivFin.symm; let f : (Fin S.card → Multiplicative ℤ) →* G :=
    { toFun := fun v ↦ ∏ i : Fin S.card, ((e i : G) ^ Multiplicative.toAdd (v i)),
      map_one' := by simp,
      map_mul' := fun u v ↦ by
        simp only [Pi.mul_apply, toAdd_mul, zpow_add]; exact Finset.prod_mul_distrib }
  have hf : Function.Surjective f := fun g ↦ by
    refine Subgroup.closure_induction (p := fun x _ ↦ ∃ v, f v = x) ?_ ⟨1, map_one f⟩
      (fun _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u * v, by rw [map_mul, hu, hv]⟩)
      (fun _ _ ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [map_inv, hu]⟩) (hS ▸ Subgroup.mem_top g)
    intro x hx; let i : Fin S.card := e.symm ⟨x, hx⟩
    refine ⟨Pi.mulSingle i (Multiplicative.ofAdd 1), ?_⟩
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]; rw [Finset.prod_eq_single i]
    · simp [i]
    · intro j _ hji; simp [Pi.mulSingle_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have := hasPolynomialGrowth_fin_multiplicative_int S.card
  exact HasPolynomialGrowth.of_surjective f hf

/-- Every finitely generated `CommGroup` has polynomial word growth. -/
theorem HasPolynomialGrowth.of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] :
    HasPolynomialGrowth G := inferInstance

/-- Direct products of groups of subexponential word growth have subexponential word growth. -/
instance instHasSubexponentialGrowthProd {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [HasSubexponentialGrowth G₁] [HasSubexponentialGrowth G₂] :
    HasSubexponentialGrowth (G₁ × G₂) := by
  classical
  obtain ⟨S₁, hS₁, hr₁⟩ := hasSubexponentialGrowth_iff_exists.mp ‹HasSubexponentialGrowth G₁›
  obtain ⟨S₂, hS₂, hr₂⟩ := hasSubexponentialGrowth_iff_exists.mp ‹HasSubexponentialGrowth G₂›
  refine hasSubexponentialGrowth_iff_exists.mpr
    ⟨prodGenFinset S₁ S₂, closure_prodGenFinset_eq_top hS₁ hS₂,
      le_antisymm ?_ (one_le_growthRate _)⟩
  have hprod_tend :
      Tendsto (fun n : ℕ ↦ (wordGrowth S₁ n : ℝ) ^ (n : ℝ)⁻¹ * (wordGrowth S₂ n : ℝ) ^ (n : ℝ)⁻¹)
        atTop (𝓝 1) := by
    simpa only [hr₁, hr₂, mul_one] using
      (tendsto_wordGrowth_rpow_inv S₁).mul (tendsto_wordGrowth_rpow_inv S₂)
  refine le_of_tendsto_of_tendsto (tendsto_wordGrowth_rpow_inv (prodGenFinset S₁ S₂))
    hprod_tend ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast wordGrowth_prodGenFinset_le S₁ S₂ n) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- If a finitely generated group `G` surjects onto a group `Q` of exponential word growth, then
`G` also has exponential word growth. -/
theorem HasExponentialGrowth.of_surjective_right {G Q : Type*} [Group G] [Group Q]
    [Group.FG G] [HasExponentialGrowth Q] (f : G →* Q) (hf : Function.Surjective f) :
    HasExponentialGrowth G := by
  by_contra hnot
  have : HasSubexponentialGrowth G := hasSubexponentialGrowth_iff_not_hasExponentialGrowth.mpr hnot
  have : HasSubexponentialGrowth Q := HasSubexponentialGrowth.of_surjective f hf
  exact HasSubexponentialGrowth.not_hasExponentialGrowth ‹HasExponentialGrowth Q›

/-- Exponential word growth is invariant under multiplicative group isomorphism. -/
theorem hasExponentialGrowth_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasExponentialGrowth G ↔ HasExponentialGrowth H := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have : Group.FG G := hG.toIsMulFG
    have : Group.FG H := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
    exact HasExponentialGrowth.of_surjective_right e.symm.toMonoidHom e.symm.surjective
  · have : Group.FG H := hH.toIsMulFG
    have : Group.FG G := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact HasExponentialGrowth.of_surjective_right e.toMonoidHom e.surjective

/-- Intermediate word growth is invariant under multiplicative group isomorphism. -/
theorem hasIntermediateGrowth_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasIntermediateGrowth G ↔ HasIntermediateGrowth H := by
  rw [hasIntermediateGrowth_iff, hasIntermediateGrowth_iff, hasSubexponentialGrowth_congr e,
    hasPolynomialGrowth_congr e]

/-- Domain-authentic `[Nontrivial]` witness for `Group.HasPolynomialGrowth` (`Multiplicative ℤ`),
which simultaneously satisfies `¬ Group.HasExponentialGrowth`. -/
theorem exists_nontrivial_hasPolynomialGrowth : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      HasPolynomialGrowth G ∧ ¬ HasExponentialGrowth G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance,
    HasPolynomialGrowth.not_hasExponentialGrowth⟩

/-- The metabelian Baumslag–Solitar group `BaumslagSolitarOne 2` has exponential word growth. -/
instance instHasExponentialGrowthBaumslagSolitarTwo : HasExponentialGrowth (BaumslagSolitarOne 2) :=
  hasExponentialGrowth_iff_exists.mpr
    ⟨BaumslagSolitarOne.bs12GenFinset, BaumslagSolitarOne.closure_bs12GenFinset_eq_top,
      BaumslagSolitarOne.one_lt_growthRate_bs12GenFinset⟩

/-- Every finitely generated non-cyclic free group `FreeGroup α` (`[Finite α] [Nontrivial α]`) has
exponential word growth. -/
instance instHasExponentialGrowthFreeGroup {α : Type*} [Finite α] [Nontrivial α] :
    HasExponentialGrowth (FreeGroup α) := by
  let _ : Fintype α := Fintype.ofFinite α; by_contra hnot
  exact not_hasSubexponentialGrowth_freeGroup
    (hasSubexponentialGrowth_iff_not_hasExponentialGrowth.mpr hnot)

/-- Domain-authentic `[Nontrivial]` witness for `Group.HasExponentialGrowth`
(`BaumslagSolitarOne 2`), which simultaneously satisfies `¬ Group.HasPolynomialGrowth`. -/
theorem exists_nontrivial_hasExponentialGrowth : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      HasExponentialGrowth G ∧ ¬ HasPolynomialGrowth G :=
  ⟨BaumslagSolitarOne 2, inferInstance, inferInstance, inferInstance,
    fun h ↦ @HasPolynomialGrowth.not_hasExponentialGrowth _ _ h inferInstance⟩

end GrowthRegimes

end Group
