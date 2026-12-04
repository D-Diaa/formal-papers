module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenWeyl
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Discrete Fourier Orthogonality and Unitarity of Affine $\mathfrak{so}_{2r}$ $S$-Matrices

Constructs the fundamental domain bijection `P_+^k(D_r) × W(D_r) ≃ (2P / L_m)_reg` on the
quotient box `SoEvenBox r m` of cardinality $4m^r$, proves discrete Fourier orthogonality
`sum_soEvenBox_exp`, and deduces Hermitian unitarity `soEvenSMatrixKP_orthog` and
`soEvenSMatrix_orthog` for $r \ge 4$, $k \ge 1$.
-/

@[expose] public section

namespace CategoryTheory
open scoped BigOperators Matrix

/-! ### Finite Fundamental Box $2P / L_m$ and Discrete Fourier Orthogonality -/

/-- Explicit finite box of size $4m^r$ indexing the quotient group $2P(D_r) / L_m$. -/
abbrev SoEvenBox (r m : ℕ) : Type := Fin 2 × (Fin (r - 1) → Fin m) × Fin (2 * m)

lemma card_soEvenBox {r m : ℕ} (hr : 1 ≤ r) : Fintype.card (SoEvenBox r m) = 4 * m ^ r := by
  simp only [SoEvenBox, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hpow : m ^ (r - 1) * m = m ^ r := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  calc 2 * (m ^ (r - 1) * (2 * m)) = 4 * (m ^ (r - 1) * m) := by ring
    _ = 4 * m ^ r := by rw [hpow]

/-- Embed a box representative into the parity-homogeneous lattice
$2P(D_r) \subset \mathbb{Z}^r$. -/
def soEvenBoxToVec {r m : ℕ} (u : SoEvenBox r m) (a : Fin r) : ℤ :=
  if h : a.1 < r - 1 then 2 * ((u.2.1 ⟨a.1, h⟩).1 : ℤ) + (u.1.1 : ℤ)
  else 2 * (u.2.2.1 : ℤ) + (u.1.1 : ℤ)

@[simp] lemma soEvenBoxToVec_mod_two {r m : ℕ} (u : SoEvenBox r m) (a : Fin r) :
    soEvenBoxToVec u a % 2 = (u.1.1 : ℤ) := by
  unfold soEvenBoxToVec
  have hu : u.1.1 < 2 := u.1.2
  split_ifs <;> omega

lemma isSoEvenLattice_boxToVec {r m : ℕ} (u : SoEvenBox r m) :
    IsSoEvenLattice r (soEvenBoxToVec u) := fun a b ↦ by
  rw [soEvenBoxToVec_mod_two, soEvenBoxToVec_mod_two]

/-- Reduce any vector `x ∈ 2P(D_r)` modulo $L_m$ to its canonical representative in `SoEvenBox`. -/
def soEvenReduceMod {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m) (x : Fin r → ℤ) : SoEvenBox r m :=
  let p : Fin 2 := ⟨(x ⟨0, hr⟩ % 2).toNat, by omega⟩
  let f : Fin (r - 1) → Fin m := fun a ↦
    ⟨((x ⟨a.1, by omega⟩ % (2 * (m : ℤ))) / 2).toNat, by
      have h1 := Int.emod_nonneg (x ⟨a.1, by omega⟩) (by omega : (2 * (m : ℤ)) ≠ 0)
      have h2 := Int.emod_lt_of_pos (x ⟨a.1, by omega⟩) (by omega : (0 : ℤ) < 2 * (m : ℤ))
      omega⟩
  let s : ℤ := ∑ a : Fin (r - 1), x ⟨a.1, by omega⟩ / (2 * (m : ℤ))
  let ylast : ℤ := x ⟨r - 1, by omega⟩ - 2 * (m : ℤ) * s
  let last : Fin (2 * m) := ⟨((ylast % (4 * (m : ℤ))) / 2).toNat, by
    have h1 := Int.emod_nonneg ylast (by omega : (4 * (m : ℤ)) ≠ 0)
    have h2 := Int.emod_lt_of_pos ylast (by omega : (0 : ℤ) < 4 * (m : ℤ))
    omega⟩
  ⟨p, f, last⟩

/-- Reduction modulo $L_m$ differs from `x ∈ 2P` by an element of the period lattice $L_m$. -/
lemma isSoEvenPeriod_sub_reduceMod {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m) {x : Fin r → ℤ}
    (hx : IsSoEvenLattice r x) :
    IsSoEvenPeriod r m (fun a ↦ x a - soEvenBoxToVec (soEvenReduceMod hr hm x) a) := by
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  have h4m0 : (4 * (m : ℤ)) ≠ 0 := by omega
  let s : ℤ := ∑ a : Fin (r - 1), x ⟨a.1, by omega⟩ / (2 * (m : ℤ))
  let ylast : ℤ := x ⟨r - 1, by omega⟩ - 2 * (m : ℤ) * s
  have hp_eq : ∀ a : Fin r, x a % 2 = (((soEvenReduceMod hr hm x).1.1 : ℕ) : ℤ) := fun a ↦ by
    have h := hx a ⟨0, hr⟩
    dsimp only [soEvenReduceMod]
    omega
  have hcoord : ∀ a : Fin r,
      x a - soEvenBoxToVec (soEvenReduceMod hr hm x) a =
        if h : a.1 < r - 1 then 2 * (m : ℤ) * (x a / (2 * (m : ℤ)))
        else 2 * (m : ℤ) * (s + 2 * (ylast / (4 * (m : ℤ)))) := fun a ↦ by
    unfold soEvenBoxToVec
    split_ifs with h
    · have hrem : (x a % (2 * (m : ℤ))) % 2 = x a % 2 := by
        have hdiv := Int.mul_ediv_add_emod (x a) (2 * (m : ℤ))
        rw [mul_assoc] at hdiv
        omega
      have h1 := Int.emod_nonneg (x a) hm0
      have h2 := Int.emod_lt_of_pos (x a) (by omega : (0 : ℤ) < 2 * (m : ℤ))
      have hdiv := Int.mul_ediv_add_emod (x a) (2 * (m : ℤ))
      have hp := hp_eq a
      dsimp only [soEvenReduceMod] at hp ⊢
      have heq : (⟨a.1, by omega⟩ : Fin r) = a := Fin.ext rfl
      rw [heq]
      omega
    · have ha2 : a.1 < r := a.2
      have ha_last : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha_last]
      have hrem : (ylast % (4 * (m : ℤ))) % 2 = x ⟨r - 1, by omega⟩ % 2 := by
        have hdiv := Int.mul_ediv_add_emod ylast (4 * (m : ℤ))
        have hyl : ylast = x ⟨r - 1, by omega⟩ - 2 * ((m : ℤ) * s) := by dsimp only [ylast]; ring
        have h4 : 4 * (m : ℤ) * (ylast / (4 * (m : ℤ))) =
            2 * (2 * (m : ℤ) * (ylast / (4 * (m : ℤ)))) := by ring
        rw [h4] at hdiv
        omega
      have h1 := Int.emod_nonneg ylast h4m0
      have h2 := Int.emod_lt_of_pos ylast (by omega : (0 : ℤ) < 4 * (m : ℤ))
      have hdiv := Int.mul_ediv_add_emod ylast (4 * (m : ℤ))
      have hp := hp_eq ⟨r - 1, by omega⟩
      dsimp only [soEvenReduceMod] at hp ⊢
      change x ⟨r - 1, by omega⟩ -
          (2 * (((ylast % (4 * (m : ℤ))) / 2).toNat : ℤ) +
            ((x ⟨0, hr⟩ % 2).toNat : ℤ)) =
          2 * (m : ℤ) * (s + 2 * (ylast / (4 * (m : ℤ))))
      have hyl : x ⟨r - 1, by omega⟩ = ylast + 2 * (m : ℤ) * s := by dsimp only [ylast]; ring
      have hmul : 2 * (m : ℤ) * (s + 2 * (ylast / (4 * (m : ℤ)))) =
          2 * (m : ℤ) * s + 4 * (m : ℤ) * (ylast / (4 * (m : ℤ))) := by ring
      rw [hyl, hmul]
      omega
  constructor
  · intro a; dsimp only; rw [hcoord a]; split_ifs <;> simp
  · have hq : ∀ a : Fin r, (x a - soEvenBoxToVec (soEvenReduceMod hr hm x) a) / (2 * (m : ℤ)) =
        if h : a.1 < r - 1 then x a / (2 * (m : ℤ)) else s + 2 * (ylast / (4 * (m : ℤ))) :=
      fun a ↦ by
        rw [hcoord a]; split_ifs
        · exact Int.mul_ediv_cancel_left _ hm0
        · exact Int.mul_ediv_cancel_left _ hm0
    simp_rw [hq]
    have hsplit : ∑ a : Fin r, (if h : a.1 < r - 1 then x a / (2 * (m : ℤ))
          else s + 2 * (ylast / (4 * (m : ℤ)))) =
        (s + 2 * (ylast / (4 * (m : ℤ)))) +
          ∑ a ∈ Finset.univ.erase ⟨r - 1, by omega⟩, x a / (2 * (m : ℤ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r - 1, by omega⟩)]
      have hnot : ¬ (r - 1 < r - 1) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hlt : a.1 < r - 1 := by
        have hne : a ≠ ⟨r - 1, by omega⟩ := (Finset.mem_erase.mp ha).1
        have : a.1 ≠ r - 1 := fun h ↦ hne (Fin.ext h)
        omega
      simp [hlt]
    have herase : ∑ a ∈ Finset.univ.erase ⟨r - 1, by omega⟩, x a / (2 * (m : ℤ)) = s := by
      dsimp only [s]
      refine Finset.sum_bij (fun a ha ↦ ⟨a.1, by
          have hne : a ≠ ⟨r - 1, by omega⟩ := (Finset.mem_erase.mp ha).1
          have : a.1 ≠ r - 1 := fun h ↦ hne (Fin.ext h)
          omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
          Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit, herase]
    exact ⟨s + ylast / (4 * (m : ℤ)), by ring⟩

/-- Two box elements differing by a period vector in $L_m$ are equal. -/
lemma eq_of_isSoEvenPeriod_boxToVec_sub {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m)
    {u₁ u₂ : SoEvenBox r m}
    (hper : IsSoEvenPeriod r m (fun a ↦ soEvenBoxToVec u₁ a - soEvenBoxToVec u₂ a)) :
    u₁ = u₂ := by
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  have hlt_coord : ∀ a : Fin (r - 1),
      soEvenBoxToVec u₁ ⟨a.1, by omega⟩ = soEvenBoxToVec u₂ ⟨a.1, by omega⟩ := fun a ↦ by
    obtain ⟨q, hq⟩ := hper.1 ⟨a.1, by omega⟩
    dsimp only at hq
    have h1 : |soEvenBoxToVec u₁ ⟨a.1, by omega⟩ - soEvenBoxToVec u₂ ⟨a.1, by omega⟩| <
        2 * (m : ℤ) := by
      unfold soEvenBoxToVec
      simp only [a.2, ↓reduceDIte]
      have ha1 := (u₁.2.1 a).2; have ha2 := (u₂.2.1 a).2
      have hp1 := u₁.1.2; have hp2 := u₂.1.2
      rw [abs_lt]; constructor <;> omega
    have hq0 : q = 0 := by
      rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (m : ℤ))] at h1
      have hnn := abs_nonneg q
      have : |q| < 1 := by nlinarith
      exact abs_eq_zero.mp (by omega)
    rw [hq0, mul_zero] at hq
    omega
  have hq_zero : ∀ a : Fin r, a.1 < r - 1 →
      (soEvenBoxToVec u₁ a - soEvenBoxToVec u₂ a) / (2 * (m : ℤ)) = 0 := fun a ha ↦ by
    have := hlt_coord ⟨a.1, ha⟩
    have heq : (⟨a.1, by omega⟩ : Fin r) = a := Fin.ext rfl
    rw [heq] at this; rw [this, sub_self, Int.zero_ediv]
  have hsum_last : ∑ a : Fin r, (soEvenBoxToVec u₁ a - soEvenBoxToVec u₂ a) / (2 * (m : ℤ)) =
      (soEvenBoxToVec u₁ ⟨r - 1, by omega⟩ - soEvenBoxToVec u₂ ⟨r - 1, by omega⟩) /
        (2 * (m : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r - 1, by omega⟩)]
    have hzero : ∑ a ∈ Finset.univ.erase ⟨r - 1, by omega⟩,
        (soEvenBoxToVec u₁ a - soEvenBoxToVec u₂ a) / (2 * (m : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ hq_zero a ?_
      have hne : a ≠ ⟨r - 1, by omega⟩ := (Finset.mem_erase.mp ha).1
      have : a.1 ≠ r - 1 := fun h ↦ hne (Fin.ext h)
      omega
    rw [hzero, add_zero]
  have heven_last : Even ((soEvenBoxToVec u₁ ⟨r - 1, by omega⟩ -
      soEvenBoxToVec u₂ ⟨r - 1, by omega⟩) / (2 * (m : ℤ))) := by
    rw [← hsum_last]; exact hper.2
  have hlast_eq : soEvenBoxToVec u₁ ⟨r - 1, by omega⟩ = soEvenBoxToVec u₂ ⟨r - 1, by omega⟩ := by
    obtain ⟨q, hq⟩ := hper.1 ⟨r - 1, by omega⟩
    dsimp only at hq
    rw [hq, Int.mul_ediv_cancel_left q hm0] at heven_last
    obtain ⟨t, ht⟩ := heven_last
    have hbound : |soEvenBoxToVec u₁ ⟨r - 1, by omega⟩ - soEvenBoxToVec u₂ ⟨r - 1, by omega⟩| <
        4 * (m : ℤ) := by
      unfold soEvenBoxToVec
      have hnot : ¬ (r - 1 < r - 1) := by omega
      simp only [hnot, ↓reduceDIte]
      have hl1 := u₁.2.2.2; have hl2 := u₂.2.2.2
      have hp1 := u₁.1.2; have hp2 := u₂.1.2
      rw [abs_lt]; constructor <;> omega
    have h4 : soEvenBoxToVec u₁ ⟨r - 1, by omega⟩ - soEvenBoxToVec u₂ ⟨r - 1, by omega⟩ =
        4 * (m : ℤ) * t := by rw [hq, ht]; ring
    have ht0 : t = 0 := by
      rw [h4, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 4 * (m : ℤ))] at hbound
      have hnn := abs_nonneg t
      have : |t| < 1 := by nlinarith
      exact abs_eq_zero.mp (by omega)
    rw [ht0, mul_zero] at h4
    omega
  have hp_eq : u₁.1 = u₂.1 := by
    apply Fin.ext
    have h1 := hlast_eq
    unfold soEvenBoxToVec at h1
    have hnot : ¬ (r - 1 < r - 1) := by omega
    simp only [hnot, ↓reduceDIte] at h1
    have hp1 := u₁.1.2; have hp2 := u₂.1.2
    omega
  apply Prod.ext hp_eq
  apply Prod.ext
  · ext a
    have ha := hlt_coord a
    unfold soEvenBoxToVec at ha
    simp only [a.2, ↓reduceDIte, hp_eq] at ha
    have hfin : (⟨a.1, a.2⟩ : Fin (r - 1)) = a := Fin.ext rfl
    rw [hfin] at ha
    omega
  · apply Fin.ext
    have hl := hlast_eq
    unfold soEvenBoxToVec at hl
    have hnot : ¬ (r - 1 < r - 1) := by omega
    simp only [hnot, ↓reduceDIte, hp_eq] at hl
    omega

/-- Period subgroup is closed under negation and addition. -/
lemma isSoEvenPeriod_neg {r m : ℕ} (hm : 0 < m) {x : Fin r → ℤ}
    (hx : IsSoEvenPeriod r m x) : IsSoEvenPeriod r m (fun a ↦ -x a) := by
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  constructor
  · intro a; exact dvd_neg.mpr (hx.1 a)
  · have hq : ∀ a : Fin r, (-x a) / (2 * (m : ℤ)) = -(x a / (2 * (m : ℤ))) := fun a ↦ by
      rcases hx.1 a with ⟨q, hq⟩
      rw [hq, ← mul_neg, Int.mul_ediv_cancel_left _ hm0, Int.mul_ediv_cancel_left _ hm0]
    simp_rw [hq, Finset.sum_neg_distrib]
    exact hx.2.neg

lemma isSoEvenPeriod_add {r m : ℕ} (hm : 0 < m) {x y : Fin r → ℤ}
    (hx : IsSoEvenPeriod r m x) (hy : IsSoEvenPeriod r m y) :
    IsSoEvenPeriod r m (fun a ↦ x a + y a) := by
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  constructor
  · intro a; exact dvd_add (hx.1 a) (hy.1 a)
  · have hq : ∀ a : Fin r, (x a + y a) / (2 * (m : ℤ)) =
        x a / (2 * (m : ℤ)) + y a / (2 * (m : ℤ)) := fun a ↦ by
      rcases hx.1 a with ⟨q₁, hq₁⟩; rcases hy.1 a with ⟨q₂, hq₂⟩
      rw [hq₁, hq₂, ← mul_add, Int.mul_ediv_cancel_left _ hm0, Int.mul_ediv_cancel_left _ hm0,
        Int.mul_ediv_cancel_left _ hm0]
    simp_rw [hq, Finset.sum_add_distrib]
    exact hx.2.add hy.2

lemma isSoEvenPeriod_sub {r m : ℕ} (hm : 0 < m) {x y : Fin r → ℤ}
    (hx : IsSoEvenPeriod r m x) (hy : IsSoEvenPeriod r m y) :
    IsSoEvenPeriod r m (fun a ↦ x a - y a) := by
  simpa [sub_eq_add_neg] using isSoEvenPeriod_add hm hx (isSoEvenPeriod_neg hm hy)

/-- `soEvenReduceMod` is invariant under translation by $L_m$. -/
lemma soEvenReduceMod_eq_of_period {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m) {x y : Fin r → ℤ}
    (hx : IsSoEvenLattice r x) (hy : IsSoEvenLattice r y)
    (hper : IsSoEvenPeriod r m (fun a ↦ x a - y a)) :
    soEvenReduceMod hr hm x = soEvenReduceMod hr hm y := by
  refine eq_of_isSoEvenPeriod_boxToVec_sub hr hm ?_
  have h1 := isSoEvenPeriod_sub_reduceMod hr hm hx
  have h2 := isSoEvenPeriod_sub_reduceMod hr hm hy
  have h3 := isSoEvenPeriod_sub hm h2 h1
  have h4 := isSoEvenPeriod_add hm h3 hper
  have heq : (fun a ↦ soEvenBoxToVec (soEvenReduceMod hr hm x) a -
      soEvenBoxToVec (soEvenReduceMod hr hm y) a) =
      fun a ↦ (y a - soEvenBoxToVec (soEvenReduceMod hr hm y) a) -
        (x a - soEvenBoxToVec (soEvenReduceMod hr hm x) a) + (x a - y a) := by
    ext a; ring
  rw [heq]; exact h4

/-- `soEvenReduceMod` is left-inverse to `soEvenBoxToVec`. -/
lemma soEvenReduceMod_boxToVec {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m) (u : SoEvenBox r m) :
    soEvenReduceMod hr hm (soEvenBoxToVec u) = u := by
  refine eq_of_isSoEvenPeriod_boxToVec_sub hr hm ?_
  have h := isSoEvenPeriod_neg hm (isSoEvenPeriod_sub_reduceMod hr hm (isSoEvenLattice_boxToVec u))
  convert h using 1; ext a; ring

/-- Discrete Fourier orthogonality on the finite quotient box `SoEvenBox r m`. -/
theorem sum_soEvenBox_exp {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m) {x : Fin r → ℤ}
    [Decidable (IsSoEvenPeriod r m x)] (hx : IsSoEvenLattice r x) :
    ∑ u : SoEvenBox r m,
        Complex.exp (Complex.I * Real.pi *
          (∑ a : Fin r, (x a : ℂ) * (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ))) =
      if IsSoEvenPeriod r m x then (4 * (m : ℂ) ^ r) else 0 := by
  let χ : (Fin r → ℤ) → ℂ := fun y ↦
    Complex.exp (Complex.I * Real.pi * (∑ a : Fin r, (x a : ℂ) * (y a : ℂ)) / (2 * (m : ℂ)))
  have hχ_add : ∀ y₁ y₂ : Fin r → ℤ, χ (fun a ↦ y₁ a + y₂ a) = χ y₁ * χ y₂ := fun y₁ y₂ ↦ by
    dsimp only [χ]; rw [← Complex.exp_add]; congr 1
    have hsum : ∑ a : Fin r, (x a : ℂ) * ((y₁ a + y₂ a : ℤ) : ℂ) =
        ∑ a : Fin r, (x a : ℂ) * (y₁ a : ℂ) + ∑ a : Fin r, (x a : ℂ) * (y₂ a : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
    rw [hsum]; ring
  have hχ_per : ∀ y₁ y₂ : Fin r → ℤ, IsSoEvenPeriod r m (fun a ↦ y₁ a - y₂ a) →
      χ y₁ = χ y₂ := fun y₁ y₂ hper ↦ by
    have h1 : χ y₁ = χ y₂ * χ (fun a ↦ y₁ a - y₂ a) := by
      have heq : y₁ = fun a ↦ y₂ a + (y₁ a - y₂ a) := by ext a; ring
      conv_lhs => rw [heq]
      exact hχ_add y₂ (fun a ↦ y₁ a - y₂ a)
    have h2 : χ (fun a ↦ y₁ a - y₂ a) = 1 := exp_pairing_eq_one_of_period hm hx hper
    rw [h1, h2, mul_one]
  split_ifs with hper
  · have hone : ∀ u : SoEvenBox r m, χ (soEvenBoxToVec u) = 1 := fun u ↦ by
      have hcomm : ∑ a : Fin r, (x a : ℂ) * (soEvenBoxToVec u a : ℂ) =
          ∑ a : Fin r, (soEvenBoxToVec u a : ℂ) * (x a : ℂ) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      dsimp only [χ]; rw [hcomm]
      exact exp_pairing_eq_one_of_period hm (isSoEvenLattice_boxToVec u) hper
    change ∑ u : SoEvenBox r m, χ (soEvenBoxToVec u) = _
    simp_rw [hone, Finset.sum_const, Finset.card_univ, card_soEvenBox hr, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · -- Produce a witness `v ∈ 2P` with `χ v ≠ 1`, then shift the sum over `SoEvenBox r m`.
    have hex : ∃ v : Fin r → ℤ, IsSoEvenLattice r v ∧ χ v ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hper
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hdiv : ∀ a : Fin r, (2 * (m : ℤ)) ∣ x a := fun a ↦ by
        let v : Fin r → ℤ := fun b ↦ if b = a then 2 else 0
        have hv_lat : IsSoEvenLattice r v := fun b c ↦ by dsimp only [v]; split_ifs <;> omega
        have h1 := hall v hv_lat
        have harg : Complex.I * Real.pi * (∑ b : Fin r, (x b : ℂ) * (v b : ℂ)) / (2 * (m : ℂ)) =
            ((x a : ℂ) / (m : ℂ)) * (Real.pi * Complex.I) := by
          have hs : ∑ b : Fin r, (x b : ℂ) * (v b : ℂ) = (x a : ℂ) * 2 := by
            have : ∀ b : Fin r, (x b : ℂ) * (v b : ℂ) = if b = a then (x a : ℂ) * 2 else 0 :=
              fun b ↦ by dsimp only [v]; split_ifs with h <;> simp [h]
            simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hs]; field_simp [hmC]
        dsimp only [χ] at h1; rw [harg] at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
        have hrat : (x a : ℂ) = ((2 * (m : ℤ) * n : ℤ) : ℂ) := by
          have h2 : (x a : ℂ) / (m : ℂ) = 2 * (n : ℂ) := by
            apply mul_right_cancel₀ hpi
            calc (x a : ℂ) / (m : ℂ) * (Real.pi * Complex.I)
                = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
              _ = 2 * (n : ℂ) * (Real.pi * Complex.I) := by ring
          have h3 : (x a : ℂ) = 2 * (n : ℂ) * (m : ℂ) := (div_eq_iff hmC).mp h2
          push_cast; rw [h3]; ring
        exact ⟨n, Int.cast_injective hrat⟩
      refine ⟨hdiv, ?_⟩
      let v1 : Fin r → ℤ := fun _ ↦ 1
      have hv1_lat : IsSoEvenLattice r v1 := fun _ _ ↦ rfl
      have h1 := hall v1 hv1_lat
      have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
      have harg : Complex.I * Real.pi * (∑ a : Fin r, (x a : ℂ) * (v1 a : ℂ)) / (2 * (m : ℂ)) =
          ((∑ a : Fin r, x a / (2 * (m : ℤ)) : ℤ) : ℂ) * (Real.pi * Complex.I) := by
        have hs : ∑ a : Fin r, (x a : ℂ) * (v1 a : ℂ) =
            (2 * (m : ℂ)) * ((∑ a : Fin r, x a / (2 * (m : ℤ)) : ℤ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rcases hdiv a with ⟨q, hq⟩
          dsimp only [v1]
          rw [hq, Int.mul_ediv_cancel_left q hm0]; push_cast; ring
        rw [hs]; field_simp [hmC]
      dsimp only [χ] at h1; rw [harg, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
      have hC : ((∑ a : Fin r, x a / (2 * (m : ℤ)) : ℤ) : ℂ) = ((n + n : ℤ) : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc ((∑ a : Fin r, x a / (2 * (m : ℤ)) : ℤ) : ℂ) * (Real.pi * Complex.I)
            = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = ((n + n : ℤ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
      exact ⟨n, Int.cast_injective hC⟩
    obtain ⟨v, hv_lat, hv_ne⟩ := hex
    let shift : SoEvenBox r m → SoEvenBox r m := fun u ↦
      soEvenReduceMod hr hm (fun a ↦ soEvenBoxToVec u a + v a)
    let unshift : SoEvenBox r m → SoEvenBox r m := fun u ↦
      soEvenReduceMod hr hm (fun a ↦ soEvenBoxToVec u a - v a)
    have hlat_add : ∀ u : SoEvenBox r m, IsSoEvenLattice r (fun a ↦ soEvenBoxToVec u a + v a) :=
      fun u a b ↦ by
        have h1 := isSoEvenLattice_boxToVec u a b
        have h2 := hv_lat a b
        dsimp only; omega
    have hlat_sub : ∀ u : SoEvenBox r m, IsSoEvenLattice r (fun a ↦ soEvenBoxToVec u a - v a) :=
      fun u a b ↦ by
        have h1 := isSoEvenLattice_boxToVec u a b
        have h2 := hv_lat a b
        dsimp only; omega
    have hshift_inv : ∀ u : SoEvenBox r m, unshift (shift u) = u := fun u ↦ by
      dsimp only [shift, unshift]
      have hper1 := isSoEvenPeriod_sub_reduceMod hr hm (hlat_add u)
      have hper2 : IsSoEvenPeriod r m (fun a ↦
          (soEvenBoxToVec (soEvenReduceMod hr hm (fun b ↦ soEvenBoxToVec u b + v b)) a - v a) -
          soEvenBoxToVec u a) := by
        have hneg := isSoEvenPeriod_neg hm hper1
        have heq : (fun a ↦ (soEvenBoxToVec
              (soEvenReduceMod hr hm (fun b ↦ soEvenBoxToVec u b + v b)) a - v a) -
              soEvenBoxToVec u a) =
            fun a ↦ -((soEvenBoxToVec u a + v a) -
              soEvenBoxToVec (soEvenReduceMod hr hm (fun b ↦ soEvenBoxToVec u b + v b)) a) := by
          ext a; ring
        rw [heq]; exact hneg
      rw [soEvenReduceMod_eq_of_period hr hm (hlat_sub _) (isSoEvenLattice_boxToVec u) hper2,
        soEvenReduceMod_boxToVec]
    have hunshift_inv : ∀ u : SoEvenBox r m, shift (unshift u) = u := fun u ↦ by
      dsimp only [shift, unshift]
      have hper1 := isSoEvenPeriod_sub_reduceMod hr hm (hlat_sub u)
      have hper2 : IsSoEvenPeriod r m (fun a ↦
          (soEvenBoxToVec (soEvenReduceMod hr hm (fun b ↦ soEvenBoxToVec u b - v b)) a + v a) -
          soEvenBoxToVec u a) := by
        have hneg := isSoEvenPeriod_neg hm hper1
        have heq : (fun a ↦ (soEvenBoxToVec
              (soEvenReduceMod hr hm (fun b ↦ soEvenBoxToVec u b - v b)) a + v a) -
              soEvenBoxToVec u a) =
            fun a ↦ -((soEvenBoxToVec u a - v a) -
              soEvenBoxToVec (soEvenReduceMod hr hm (fun b ↦ soEvenBoxToVec u b - v b)) a) := by
          ext a; ring
        rw [heq]; exact hneg
      rw [soEvenReduceMod_eq_of_period hr hm (hlat_add _) (isSoEvenLattice_boxToVec u) hper2,
        soEvenReduceMod_boxToVec]
    let eShift : SoEvenBox r m ≃ SoEvenBox r m :=
      ⟨shift, unshift, hshift_inv, hunshift_inv⟩
    have hS : χ v * ∑ u : SoEvenBox r m, χ (soEvenBoxToVec u) =
        ∑ u : SoEvenBox r m, χ (soEvenBoxToVec u) := by
      rw [Finset.mul_sum]
      calc ∑ u : SoEvenBox r m, χ v * χ (soEvenBoxToVec u)
          = ∑ u : SoEvenBox r m, χ (fun a ↦ soEvenBoxToVec u a + v a) := by
            refine Finset.sum_congr rfl fun u _ ↦ by rw [mul_comm, hχ_add]
        _ = ∑ u : SoEvenBox r m, χ (soEvenBoxToVec (eShift u)) := by
            refine Finset.sum_congr rfl fun u _ ↦
              hχ_per _ _ (isSoEvenPeriod_sub_reduceMod hr hm (hlat_add u))
        _ = ∑ u : SoEvenBox r m, χ (soEvenBoxToVec u) :=
            Equiv.sum_comp eShift (fun u ↦ χ (soEvenBoxToVec u))
    have hmul : (χ v - 1) * ∑ u : SoEvenBox r m, χ (soEvenBoxToVec u) = 0 := by
      linear_combination hS
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hv_ne)

/-! ### Fundamental Domain Bijection and Unitarity of `soEvenSMatrixKP` -/

lemma isSoEvenLattice_twiceShifted {r k : ℕ} (v : soEvenAlcove r k) :
    IsSoEvenLattice r (soEvenTwiceShifted r k v) := by
  intro a b
  have hv := (isSoEvenAlcove_iff r k v.1).mp v.2
  rw [soEvenTwiceShifted_def, soEvenTwiceShifted_def]
  have h := hv.1 a b
  omega

/-- Injectivity of `P_+^k × W(D_r) → 2P / L_m`: if `g₁ · s(v₁) ≡ g₂ · s(v₂) (mod L_m)` then
`v₁ = v₂` and `g₁ = g₂`. -/
theorem soEvenAlcove_weyl_injective_mod_period {r k : ℕ} (hr : 4 ≤ r)
    {v₁ v₂ : soEvenAlcove r k} {g₁ g₂ : SoEvenWeyl r}
    (hper : IsSoEvenPeriod r (soEvenModulus r k)
      (fun a ↦ soEvenWeylAct g₁ (soEvenTwiceShifted r k v₁) a -
        soEvenWeylAct g₂ (soEvenTwiceShifted r k v₂) a)) :
    v₁ = v₂ ∧ g₁ = g₂ := by
  let m := soEvenModulus r k
  have hm : 0 < m := soEvenModulus_pos hr
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  let g := soEvenWeylMul (soEvenWeylInv g₂) g₁
  have hg_per : IsSoEvenPeriod r m
      (fun a ↦ soEvenWeylAct g (soEvenTwiceShifted r k v₁) a - soEvenTwiceShifted r k v₂ a) := by
    have hact := isSoEvenPeriod_weylAct hm (soEvenWeylInv g₂) hper
    have heq : (fun a ↦ soEvenWeylAct g (soEvenTwiceShifted r k v₁) a -
          soEvenTwiceShifted r k v₂ a) =
        soEvenWeylAct (soEvenWeylInv g₂) (fun a ↦ soEvenWeylAct g₁ (soEvenTwiceShifted r k v₁) a -
          soEvenWeylAct g₂ (soEvenTwiceShifted r k v₂) a) := by
      ext a
      have h1 : soEvenWeylAct g (soEvenTwiceShifted r k v₁) a =
          soEvenWeylAct (soEvenWeylInv g₂) (soEvenWeylAct g₁ (soEvenTwiceShifted r k v₁)) a := by
        rw [soEvenWeylAct_mul]
      have h2 : soEvenTwiceShifted r k v₂ a =
          soEvenWeylAct (soEvenWeylInv g₂) (soEvenWeylAct g₂ (soEvenTwiceShifted r k v₂)) a := by
        rw [soEvenWeylAct_inv_left]
      rw [h1, h2]
      simp only [soEvenWeylAct_apply]; ring
    rw [heq]; exact hact
  have hb1 := soEvenTwiceShifted_bounds hr v₁
  have hb2 := soEvenTwiceShifted_bounds hr v₂
  have habs_lt : ∀ (v : soEvenAlcove r k) (a : Fin r),
      |soEvenTwiceShifted r k v a| < 2 * (m : ℤ) := fun v a ↦ by
    have hb := soEvenTwiceShifted_bounds hr v
    have h0 : |soEvenTwiceShifted r k v a| ≤ soEvenTwiceShifted r k v ⟨0, by omega⟩ := by
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with ha0 | ha0
      · have hfin : a = ⟨0, by omega⟩ := Fin.ext ha0.symm
        rw [hfin, abs_of_pos]
        have h01 := hb.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hnn := abs_nonneg (soEvenTwiceShifted r k v ⟨1, by omega⟩); omega
      · exact le_of_lt (hb.1 ⟨0, by omega⟩ a ha0)
    have h1_pos : 0 < soEvenTwiceShifted r k v ⟨1, by omega⟩ := by
      have h12 := hb.1 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have hnn := abs_nonneg (soEvenTwiceShifted r k v ⟨2, by omega⟩); omega
    linarith [hb.2]
  have hpair_lt : ∀ (v : soEvenAlcove r k) (a b : Fin r), a ≠ b →
      |soEvenTwiceShifted r k v a| + |soEvenTwiceShifted r k v b| < 2 * (m : ℤ) :=
    fun v a b hab ↦ by
    have hb := soEvenTwiceShifted_bounds hr v
    have hord : ∀ c d : Fin r, c < d →
        |soEvenTwiceShifted r k v c| + |soEvenTwiceShifted r k v d| < 2 * (m : ℤ) :=
      fun c d hcd ↦ by
        have hc : |soEvenTwiceShifted r k v c| ≤ soEvenTwiceShifted r k v ⟨0, by omega⟩ := by
          rcases eq_or_lt_of_le (Nat.zero_le c.1) with hc0 | hc0
          · have hfin : c = ⟨0, by omega⟩ := Fin.ext hc0.symm
            rw [hfin, abs_of_pos]
            have h01 := hb.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hnn := abs_nonneg (soEvenTwiceShifted r k v ⟨1, by omega⟩); omega
          · exact le_of_lt (hb.1 ⟨0, by omega⟩ c hc0)
        have hd : |soEvenTwiceShifted r k v d| ≤ soEvenTwiceShifted r k v ⟨1, by omega⟩ := by
          rcases lt_trichotomy (1 : ℕ) d.1 with hd1 | hd1 | hd1
          · exact le_of_lt (hb.1 ⟨1, by omega⟩ d hd1)
          · have hfin : d = ⟨1, by omega⟩ := Fin.ext hd1.symm
            rw [hfin, abs_of_pos]
            have h12 := hb.1 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
            have hnn := abs_nonneg (soEvenTwiceShifted r k v ⟨2, by omega⟩); omega
          · omega
        linarith [hb.2]
    rcases lt_or_gt_of_ne hab with h | h
    · exact hord a b h
    · rw [add_comm]; exact hord b a h
  let q : Fin r → ℤ := fun a ↦
    (soEvenWeylAct g (soEvenTwiceShifted r k v₁) a - soEvenTwiceShifted r k v₂ a) / (2 * (m : ℤ))
  have hq_def : ∀ a : Fin r,
      soEvenWeylAct g (soEvenTwiceShifted r k v₁) a - soEvenTwiceShifted r k v₂ a =
        2 * (m : ℤ) * q a := fun a ↦ by
    rcases hg_per.1 a with ⟨c, hc⟩
    dsimp only at hc
    dsimp only [q]; rw [hc, Int.mul_ediv_cancel_left c hm0]
  have hq_le1 : ∀ a : Fin r, |q a| ≤ 1 := fun a ↦ by
    have htri : |soEvenWeylAct g (soEvenTwiceShifted r k v₁) a - soEvenTwiceShifted r k v₂ a| ≤
        |soEvenTwiceShifted r k v₁ (g.1 a)| + |soEvenTwiceShifted r k v₂ a| := by
      have habs : |soEvenWeylAct g (soEvenTwiceShifted r k v₁) a| =
          |soEvenTwiceShifted r k v₁ (g.1 a)| := by
        simp [soEvenWeylAct_apply, abs_mul]
      rw [← habs]; exact abs_sub _ _
    have hlt : 2 * (m : ℤ) * |q a| < 4 * (m : ℤ) := by
      have h1 := habs_lt v₁ (g.1 a); have h2 := habs_lt v₂ a
      have h3 : |2 * (m : ℤ) * q a| = 2 * (m : ℤ) * |q a| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (m : ℤ))]
      rw [← h3, ← hq_def a]; linarith
    nlinarith
  have hq_unique : ∀ a b : Fin r, a ≠ b → q a = 0 ∨ q b = 0 := fun a b hab ↦ by
    by_contra hboth
    push Not at hboth
    have ha1 : 1 ≤ |q a| := by have := abs_pos.mpr hboth.1; omega
    have hb1 : 1 ≤ |q b| := by have := abs_pos.mpr hboth.2; omega
    have hsum_ge : 4 * (m : ℤ) ≤
        (|soEvenTwiceShifted r k v₁ (g.1 a)| + |soEvenTwiceShifted r k v₁ (g.1 b)|) +
        (|soEvenTwiceShifted r k v₂ a| + |soEvenTwiceShifted r k v₂ b|) := by
      have hta : 2 * (m : ℤ) ≤ |soEvenTwiceShifted r k v₁ (g.1 a)| +
          |soEvenTwiceShifted r k v₂ a| := by
        have habs : |soEvenWeylAct g (soEvenTwiceShifted r k v₁) a| =
            |soEvenTwiceShifted r k v₁ (g.1 a)| := by simp [soEvenWeylAct_apply, abs_mul]
        have htri := abs_sub (soEvenWeylAct g (soEvenTwiceShifted r k v₁) a)
          (soEvenTwiceShifted r k v₂ a)
        rw [habs, hq_def a, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (m : ℤ))] at htri
        nlinarith
      have htb : 2 * (m : ℤ) ≤ |soEvenTwiceShifted r k v₁ (g.1 b)| +
          |soEvenTwiceShifted r k v₂ b| := by
        have habs : |soEvenWeylAct g (soEvenTwiceShifted r k v₁) b| =
            |soEvenTwiceShifted r k v₁ (g.1 b)| := by simp [soEvenWeylAct_apply, abs_mul]
        have htri := abs_sub (soEvenWeylAct g (soEvenTwiceShifted r k v₁) b)
          (soEvenTwiceShifted r k v₂ b)
        rw [habs, hq_def b, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (m : ℤ))] at htri
        nlinarith
      linarith
    have hlt1 := hpair_lt v₁ (g.1 a) (g.1 b) (fun h ↦ hab (g.1.injective h))
    have hlt2 := hpair_lt v₂ a b hab
    linarith
  have hq_all_zero : ∀ a : Fin r, q a = 0 := fun a ↦ by
    by_contra hqa
    have hsum : ∑ b : Fin r, q b = q a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hz : ∑ b ∈ Finset.univ.erase a, q b = 0 := Finset.sum_eq_zero fun b hb ↦
        (hq_unique a b (Finset.mem_erase.mp hb).1.symm).resolve_left hqa
      rw [hz, add_zero]
    have hev : Even (q a) := by rw [← hsum]; exact hg_per.2
    have hle := abs_le.mp (hq_le1 a)
    obtain ⟨t, ht⟩ := hev
    omega
  have hexact : ∀ a : Fin r, soEvenWeylAct g (soEvenTwiceShifted r k v₁) a =
      soEvenTwiceShifted r k v₂ a := fun a ↦ by
    have h := hq_def a; rw [hq_all_zero a] at h; linarith
  have habs_eq : ∀ a : Fin r, |soEvenTwiceShifted r k v₁ (g.1 a)| =
      |soEvenTwiceShifted r k v₂ a| := fun a ↦ by
    have h := congrArg abs (hexact a)
    simpa [soEvenWeylAct_apply, abs_mul] using h
  -- Strict antitonicity of `|soEvenTwiceShifted|` forces `g.1 = 1`.
  have hstrict : ∀ (v : soEvenAlcove r k),
      StrictAnti (fun a : Fin r ↦ |soEvenTwiceShifted r k v a|) := fun v a b hab ↦ by
    have hb := soEvenTwiceShifted_bounds hr v
    have hlt := hb.1 a b hab
    have hpos : 0 < soEvenTwiceShifted r k v a := by
      have := abs_nonneg (soEvenTwiceShifted r k v b); omega
    dsimp only; rwa [abs_of_pos hpos]
  have hperm_one : g.1 = 1 := by
    have hmono : ∀ a b : Fin r, a < b → g.1 a < g.1 b := fun a b hab ↦ by
      by_contra hge
      have hlt_abs := hstrict v₂ hab
      dsimp only at hlt_abs
      rw [← habs_eq a, ← habs_eq b] at hlt_abs
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · exact hab.ne (g.1.injective heq.symm)
      · exact absurd (hstrict v₁ hgt) (not_lt_of_gt hlt_abs)
    ext a
    simp only [Equiv.Perm.one_apply]
    -- A strictly monotone bijection `Fin r → Fin r` is the identity.
    have hle : ∀ c : Fin r, c.1 ≤ (g.1 c).1 := fun c ↦ by
      rcases c with ⟨n, hn⟩
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hlt := hmono ⟨n, by omega⟩ ⟨n + 1, hn⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        have hprev := ih (by omega)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
    have hge : ∀ c : Fin r, (g.1 c).1 ≤ c.1 := fun c ↦ by
      by_contra hgt
      have hsum_eq : ∑ d : Fin r, (g.1 d).1 = ∑ d : Fin r, d.1 :=
        Equiv.sum_comp g.1 (fun d : Fin r ↦ d.1)
      have hsum_lt : ∑ d : Fin r, d.1 < ∑ d : Fin r, (g.1 d).1 :=
        Finset.sum_lt_sum (fun d _ ↦ hle d) ⟨c, Finset.mem_univ c, not_le.mp hgt⟩
      omega
    exact le_antisymm (hge a) (hle a)
  have hs_false_lt : ∀ a : Fin r, a.1 < r - 1 → g.2.1 a = false := fun a ha ↦ by
    have hpos1 : 0 < soEvenTwiceShifted r k v₁ a := by
      have hlt := hb1.1 a ⟨r - 1, by omega⟩ (Fin.mk_lt_mk.mpr ha)
      have hnn := abs_nonneg (soEvenTwiceShifted r k v₁ ⟨r - 1, by omega⟩); omega
    have hpos2 : 0 < soEvenTwiceShifted r k v₂ a := by
      have hlt := hb2.1 a ⟨r - 1, by omega⟩ (Fin.mk_lt_mk.mpr ha)
      have hnn := abs_nonneg (soEvenTwiceShifted r k v₂ ⟨r - 1, by omega⟩); omega
    have h := hexact a
    simp only [soEvenWeylAct_apply, hperm_one, Equiv.Perm.one_apply] at h
    cases hb : g.2.1 a
    · rfl
    · rw [hb, boolSign_true, neg_one_mul] at h; omega
  have hs_all_false : ∀ a : Fin r, g.2.1 a = false := fun a ↦ by
    by_cases ha : a.1 < r - 1
    · exact hs_false_lt a ha
    · have ha2 : a.1 < r := a.2
      have ha_last : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha_last]
      by_contra hne
      have htrue : g.2.1 ⟨r - 1, by omega⟩ = true := by
        cases h : g.2.1 ⟨r - 1, by omega⟩ <;> simp_all
      have hsing : (Finset.univ.filter fun c : Fin r ↦ g.2.1 c) = {⟨r - 1, by omega⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hc
          by_contra hne'
          have hlt : c.1 < r - 1 := by
            have : c.1 ≠ r - 1 := fun h ↦ hne' (Fin.ext h)
            omega
          rw [hs_false_lt c hlt] at hc; exact Bool.false_ne_true hc
        · intro hc; rw [hc, htrue]
      have hev := g.2.2
      rw [hsing, Finset.card_singleton] at hev
      exact absurd hev (by decide)
  have hg_eq : g₁ = g₂ := by
    apply Prod.ext
    · have h1 : g₂.1⁻¹ * g₁.1 = 1 := by
        have : g.1 = g₁.1 * g₂.1⁻¹ := rfl
        rw [hperm_one] at this
        have h2 : g₁.1 = g₂.1 := eq_of_mul_inv_eq_one this.symm
        simp [h2]
      exact (inv_mul_eq_one.mp h1).symm
    · apply Subtype.ext; ext a
      have h2 := hs_all_false (g₂.1 a)
      simp only [g, soEvenWeylMul_snd, soEvenWeylInv_fst, soEvenWeylInv_snd, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply] at h2
      cases h2a : g₂.2.1 a <;> cases h1a : g₁.2.1 a <;> simp_all
  have hv_eq : v₁ = v₂ := by
    apply Subtype.ext; ext a
    have h := hexact a
    simp only [soEvenWeylAct_apply, hperm_one, Equiv.Perm.one_apply, hs_all_false a, boolSign_false,
      one_mul, soEvenTwiceShifted_def] at h
    omega
  exact ⟨hv_eq, hg_eq⟩

/-- Surjectivity onto regular box elements: every regular `u ∈ SoEvenBox r m` is congruent modulo
$L_m$ to `g · soEvenTwiceShifted r k v` for some `v ∈ soEvenAlcove r k` and `g ∈ SoEvenWeyl r`. -/
theorem soEvenAlcove_weyl_surjective_reg {r k : ℕ} (hr : 4 ≤ r)
    (u : SoEvenBox r (soEvenModulus r k))
    (hreg : IsSoEvenReg r (soEvenModulus r k) (soEvenBoxToVec u)) :
    ∃ (v : soEvenAlcove r k) (g : SoEvenWeyl r),
      soEvenReduceMod (by omega) (soEvenModulus_pos hr)
        (soEvenWeylAct g (soEvenTwiceShifted r k v)) = u := by
  let m := soEvenModulus r k
  have hm : 0 < m := soEvenModulus_pos hr
  have hm0 : (2 * (m : ℤ)) ≠ 0 := by omega
  let y := soEvenBoxToVec u
  have hy_lat : IsSoEvenLattice r y := isSoEvenLattice_boxToVec u
  -- Step 1: Reduce each coordinate into `(-m, m]` modulo `2m`.
  let q₀ : Fin r → ℤ := fun a ↦ (y a + (m : ℤ) - 1) / (2 * (m : ℤ))
  let r₀ : Fin r → ℤ := fun a ↦ y a - 2 * (m : ℤ) * q₀ a
  have hr₀_bnds : ∀ a : Fin r, -(m : ℤ) < r₀ a ∧ r₀ a ≤ (m : ℤ) := fun a ↦ by
    dsimp only [r₀, q₀]
    have h1 := Int.emod_nonneg (y a + (m : ℤ) - 1) hm0
    have h2 := Int.emod_lt_of_pos (y a + (m : ℤ) - 1) (by omega : (0 : ℤ) < 2 * (m : ℤ))
    have hdiv := Int.mul_ediv_add_emod (y a + (m : ℤ) - 1) (2 * (m : ℤ))
    omega
  have hr₀_dist : ∀ a b : Fin r, a ≠ b → |r₀ a| ≠ |r₀ b| := fun a b hab habs ↦ by
    have h1 := hreg a b hab
    rcases abs_eq_abs.mp habs with heq | hneg
    · exact h1.1 ⟨q₀ a - q₀ b, by dsimp only [r₀] at heq; linarith⟩
    · exact h1.2 ⟨q₀ a + q₀ b, by dsimp only [r₀] at hneg; linarith⟩
  -- Step 2: Adjust parity of `∑ q₀` if odd by shifting the coordinate of maximum `|r₀ a|`.
  obtain ⟨aStar, -, haStar_max⟩ :=
    Finset.exists_max_image Finset.univ (fun a : Fin r ↦ |r₀ a|) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hr₀_max_pos : 0 < |r₀ aStar| := by
    by_contra hle
    have h0 : |r₀ aStar| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    have h0' : |r₀ ⟨0, by omega⟩| = 0 :=
      le_antisymm (le_trans (haStar_max ⟨0, by omega⟩ (Finset.mem_univ _)) (le_of_eq h0))
        (abs_nonneg _)
    have h1' : |r₀ ⟨1, by omega⟩| = 0 :=
      le_antisymm (le_trans (haStar_max ⟨1, by omega⟩ (Finset.mem_univ _)) (le_of_eq h0))
        (abs_nonneg _)
    exact hr₀_dist ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)) (h0'.trans h1'.symm)
  let δ : ℤ := if Even (∑ a : Fin r, q₀ a) then 0 else if 0 < r₀ aStar then 1 else -1
  let q₁ : Fin r → ℤ := fun a ↦ q₀ a + if a = aStar then δ else 0
  let r₁ : Fin r → ℤ := fun a ↦ y a - 2 * (m : ℤ) * q₁ a
  have hr₁_per : IsSoEvenPeriod r m (fun a ↦ y a - r₁ a) := by
    have hdiff : ∀ a : Fin r, y a - r₁ a = 2 * (m : ℤ) * q₁ a := fun a ↦ by
      dsimp only [r₁]; ring
    constructor
    · intro a; exact ⟨q₁ a, hdiff a⟩
    · have hq : ∀ a : Fin r, (y a - r₁ a) / (2 * (m : ℤ)) = q₁ a := fun a ↦ by
        rw [hdiff a, Int.mul_ediv_cancel_left _ hm0]
      simp_rw [hq]
      have hsum : ∑ a : Fin r, q₁ a = (∑ a : Fin r, q₀ a) + δ := by
        dsimp only [q₁]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      dsimp only [δ]
      split_ifs with hev
      · simpa using hev
      · obtain ⟨t, ht⟩ := Int.not_even_iff_odd.mp hev; exact ⟨t + 1, by linarith⟩
      · obtain ⟨t, ht⟩ := Int.not_even_iff_odd.mp hev; exact ⟨t, by linarith⟩
  have hr₁_lat : IsSoEvenLattice r r₁ := fun a b ↦ by
    have h := hy_lat a b; dsimp only [r₁]; rw [mul_assoc, mul_assoc]; omega
  have hr₁_dist : ∀ a b : Fin r, a ≠ b → |r₁ a| ≠ |r₁ b| := fun a b hab habs ↦ by
    have h1 := hreg a b hab
    rcases abs_eq_abs.mp habs with heq | hneg
    · exact h1.1 ⟨q₁ a - q₁ b, by dsimp only [r₁] at heq; linarith⟩
    · exact h1.2 ⟨q₁ a + q₁ b, by dsimp only [r₁] at hneg; linarith⟩
  have hr₁_pair : ∀ a b : Fin r, a ≠ b → |r₁ a| + |r₁ b| < 2 * (m : ℤ) := by
    have hpair_lt_m : ∀ c : Fin r, c ≠ aStar → |r₀ c| < |r₀ aStar| := fun c hc ↦
      lt_of_le_of_ne (haStar_max c (Finset.mem_univ c)) (hr₀_dist c aStar hc)
    have hstar_abs : |r₁ aStar| = if Even (∑ a : Fin r, q₀ a) then |r₀ aStar|
        else 2 * (m : ℤ) - |r₀ aStar| := by
      dsimp only [r₁, q₁, δ]
      simp only [↓reduceIte]
      split_ifs with hev hpos
      · simp [r₀]
      · have h1 : y aStar - 2 * (m : ℤ) * (q₀ aStar + 1) = r₀ aStar - 2 * (m : ℤ) := by
          dsimp only [r₀]; ring
        rw [h1, abs_of_pos hpos, abs_of_neg (by linarith [(hr₀_bnds aStar).2])]; ring
      · have hneg : r₀ aStar < 0 := by
          have := hr₀_max_pos; cases lt_or_gt_of_ne (abs_pos.mp this) <;> omega
        have h1 : y aStar - 2 * (m : ℤ) * (q₀ aStar + -1) = r₀ aStar + 2 * (m : ℤ) := by
          dsimp only [r₀]; ring
        rw [h1, abs_of_neg hneg, abs_of_pos (by linarith [(hr₀_bnds aStar).1])]; ring
    have hother : ∀ c : Fin r, c ≠ aStar → r₁ c = r₀ c := fun c hc ↦ by
      dsimp only [r₁, q₁, r₀]; simp [hc]
    intro a b hab
    by_cases ha : a = aStar
    · subst ha
      rw [hstar_abs, hother b hab.symm]
      split_ifs
      · have h1 := (hr₀_bnds a); have h2 := hpair_lt_m b hab.symm
        have ha_le : |r₀ a| ≤ (m : ℤ) := abs_le.mpr ⟨by linarith, h1.2⟩
        linarith
      · linarith [hpair_lt_m b hab.symm]
    · by_cases hb : b = aStar
      · subst hb
        rw [hstar_abs, hother a hab]
        split_ifs
        · have h1 := (hr₀_bnds b); have h2 := hpair_lt_m a hab
          have hb_le : |r₀ b| ≤ (m : ℤ) := abs_le.mpr ⟨by linarith, h1.2⟩
          linarith
        · linarith [hpair_lt_m a hab]
      · rw [hother a ha, hother b hb]
        have h1 := hpair_lt_m a ha; have h2 := hpair_lt_m b hb
        have hm_le : |r₀ aStar| ≤ (m : ℤ) :=
          abs_le.mpr ⟨by linarith [(hr₀_bnds aStar).1], (hr₀_bnds aStar).2⟩
        linarith
  -- Step 3: Sort by strictly decreasing `|r₁|` and choose even signs with first `r-1` positive.
  let σ : Equiv.Perm (Fin r) := Tuple.sortDesc (fun a ↦ |r₁ a|)
  have hσ_anti : StrictAnti (fun a : Fin r ↦ |r₁ (σ a)|) := by
    have ha : Antitone (fun a : Fin r ↦ |r₁ (σ a)|) := Tuple.antitone_sortDesc (fun a ↦ |r₁ a|)
    intro a b hab
    exact lt_of_le_of_ne (ha hab.le) (hr₁_dist (σ b) (σ a) (fun h ↦ hab.ne (σ.injective h).symm))
  let s₀ : Fin r → Bool := fun a ↦ decide (r₁ (σ a) < 0)
  let s : Fin r → Bool := fun a ↦
    if a.1 < r - 1 then s₀ a
    else if Even (Finset.univ.filter fun c : Fin r ↦ c.1 < r - 1 ∧ s₀ c).card then false else true
  have hs_even : Even (Finset.univ.filter fun a : Fin r ↦ s a).card := by
    let T := Finset.univ.filter fun c : Fin r ↦ c.1 < r - 1 ∧ s₀ c
    have hlast_not : ⟨r - 1, by omega⟩ ∉ T := by simp [T]
    by_cases hev : Even T.card
    · have hfilt : (Finset.univ.filter fun a : Fin r ↦ s a) = T := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, s, hev, ↓reduceIte]
        by_cases ha : a.1 < r - 1 <;> simp [ha]
      rw [hfilt]; exact hev
    · have hfilt : (Finset.univ.filter fun a : Fin r ↦ s a) = insert ⟨r - 1, by omega⟩ T := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, T, s,
          hev, ↓reduceIte]
        by_cases ha : a.1 < r - 1
        · have hne : a ≠ ⟨r - 1, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          simp [ha, hne]
        · have ha2 : a.1 < r := a.2
          have heq : a = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          simp [heq]
      rw [hfilt, Finset.card_insert_of_notMem hlast_not]
      obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev
      exact ⟨t + 1, by omega⟩
  let hW : SoEvenWeyl r := ⟨σ, ⟨s, hs_even⟩⟩
  let z : Fin r → ℤ := soEvenWeylAct hW r₁
  have hz_lat : IsSoEvenLattice r z := isSoEvenLattice_weylAct hW hr₁_lat
  have hz_abs : ∀ a : Fin r, |z a| = |r₁ (σ a)| := fun a ↦ by
    simp [z, soEvenWeylAct_apply, hW, abs_mul]
  have hz_pos : ∀ a : Fin r, a.1 < r - 1 → 0 < z a := fun a ha ↦ by
    have hgt : |r₁ (σ ⟨r - 1, by omega⟩)| < |r₁ (σ a)| :=
      hσ_anti (Fin.mk_lt_mk.mpr ha)
    have hne : r₁ (σ a) ≠ 0 :=
      abs_pos.mp (lt_of_le_of_lt (abs_nonneg (r₁ (σ ⟨r - 1, by omega⟩))) hgt)
    dsimp only [z, soEvenWeylAct_apply, hW, s, s₀]
    simp only [ha, ↓reduceIte]
    by_cases hlt : r₁ (σ a) < 0
    · simp [hlt, boolSign_true]
    · simp [hlt, boolSign_false]; omega
  have hz_strict : ∀ a b : Fin r, a < b → |z b| < z a := fun a b hab ↦ by
    have hb2 : b.1 < r := b.2
    have ha : a.1 < r - 1 := by omega
    rw [hz_abs b, ← abs_of_pos (hz_pos a ha), hz_abs a]
    exact hσ_anti hab
  -- Step 4: Recover `v_a = z_a - 2(r - 1 - a)` and verify `IsSoEvenAlcove r k v`.
  let vVec : Fin r → ℤ := fun a ↦ z a - 2 * ((r : ℤ) - 1 - (a.1 : ℤ))
  have hv_alc : IsSoEvenAlcove r k vVec := by
    rw [isSoEvenAlcove_iff]
    have hstep : ∀ a b : Fin r, a < b → |z b| + 2 * ((b.1 : ℤ) - (a.1 : ℤ)) ≤ z a := by
      -- Prove by induction on `b.1 - a.1` using same parity of all `z c`.
      have hconsec : ∀ i : ℕ, (hi : i + 1 < r) →
          |z ⟨i + 1, hi⟩| + 2 ≤ z ⟨i, by omega⟩ := fun i hi ↦ by
        have hlt := hz_strict ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
        have hpar := hz_lat ⟨i, by omega⟩ ⟨i + 1, hi⟩
        rcases le_or_gt 0 (z ⟨i + 1, hi⟩) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hlt ⊢; omega
        · rw [abs_of_neg hneg] at hlt ⊢; omega
      intro a b hab
      obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + (d + 1) := ⟨b.1 - a.1 - 1, by omega⟩
      induction d generalizing b with
      | zero =>
        have hb2 : b.1 < r := b.2
        have h := hconsec a.1 (by omega)
        have hb_eq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have ha_eq : a = ⟨a.1, by omega⟩ := Fin.ext rfl
        rw [hb_eq] at *; push_cast; linarith
      | succ d ih =>
        have hb2 : b.1 < r := b.2
        let c : Fin r := ⟨a.1 + (d + 1), by omega⟩
        have hc_lt : a < c := Fin.mk_lt_mk.mpr (by omega)
        have h1 := ih c hc_lt rfl
        have h2 := hconsec c.1 (by dsimp only [c]; omega)
        have hb_eq : b = ⟨c.1 + 1, by dsimp only [c]; omega⟩ :=
          Fin.ext (by dsimp only [c]; omega)
        have hc_pos : 0 < z c := hz_pos c (by dsimp only [c]; omega)
        have hc_abs : |z c| = z c := abs_of_pos hc_pos
        rw [hb_eq]; simp only [c] at h1 h2 hc_abs ⊢; push_cast at h1 ⊢; linarith
    have hmono : ∀ a b : Fin r, a < b → |vVec b| ≤ vVec a := fun a b hab ↦ by
      dsimp only [vVec]
      by_cases hb : b.1 < r - 1
      · have hpos_b : 0 < z b := hz_pos b hb
        have h_vb_nn : 0 ≤ z b - 2 * ((r : ℤ) - 1 - (b.1 : ℤ)) := by
          have h := hstep b ⟨r - 1, by omega⟩ (Fin.mk_lt_mk.mpr hb)
          have hnn := abs_nonneg (z ⟨r - 1, by omega⟩)
          have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          rw [hsub] at h; linarith
        rw [abs_of_nonneg h_vb_nn]
        have h := hstep a b hab
        rw [abs_of_pos hpos_b] at h; linarith
      · have hb2 : b.1 < r := b.2
        have hb_last : b = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hb_last] at hab ⊢
        have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        have h := hstep a ⟨r - 1, by omega⟩ hab
        rw [hsub] at h ⊢; simp only [sub_self, mul_zero, sub_zero]; linarith
    have hsum01 : vVec ⟨0, by omega⟩ + vVec ⟨1, by omega⟩ ≤ 2 * (k : ℤ) := by
      have hpair := hr₁_pair (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩)
        (fun h ↦ absurd (σ.injective h) (Fin.ne_of_val_ne (by simp)))
      rw [← hz_abs ⟨0, by omega⟩, ← hz_abs ⟨1, by omega⟩,
        abs_of_pos (hz_pos ⟨0, by omega⟩ (by dsimp only; omega)),
        abs_of_pos (hz_pos ⟨1, by omega⟩ (by dsimp only; omega))] at hpair
      have hpar := hz_lat ⟨0, by omega⟩ ⟨1, by omega⟩
      have hm_eq : (m : ℤ) = (k : ℤ) + 2 * (r : ℤ) - 2 := by
        dsimp only [m]; rw [soEvenModulus_def]; omega
      dsimp only [vVec]; simp only [Nat.cast_zero, Nat.cast_one]
      omega
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_, hmono, fun _ ↦ hsum01⟩
    · dsimp only [vVec]; have h := hz_lat a b; omega
    · have hv1_nn : 0 ≤ vVec ⟨1, by omega⟩ :=
        le_trans (abs_nonneg _) (hmono ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      have hv0_nn : 0 ≤ vVec ⟨0, by omega⟩ :=
        le_trans (abs_nonneg _) (hmono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      rcases eq_or_lt_of_le (Nat.zero_le a.1) with ha0 | ha0
      · have hfin : a = ⟨0, by omega⟩ := Fin.ext ha0.symm
        rw [hfin, abs_of_nonneg hv0_nn]; linarith
      · exact le_trans (hmono ⟨0, by omega⟩ a ha0) (by linarith)
  let v : soEvenAlcove r k := ⟨vVec, hv_alc⟩
  have hsv : soEvenTwiceShifted r k v = z := by
    ext a; rw [soEvenTwiceShifted_def]; dsimp only [v, vVec]; ring
  refine ⟨v, soEvenWeylInv hW, ?_⟩
  rw [hsv]
  have hact : soEvenWeylAct (soEvenWeylInv hW) z = r₁ := soEvenWeylAct_inv_left hW r₁
  rw [hact]
  have hper_eq : IsSoEvenPeriod r m (fun a ↦ r₁ a - soEvenBoxToVec u a) := by
    have h := isSoEvenPeriod_neg hm hr₁_per
    convert h using 1; ext a; dsimp only [y]; ring
  rw [soEvenReduceMod_eq_of_period (by omega) hm hr₁_lat (isSoEvenLattice_boxToVec u) hper_eq,
    soEvenReduceMod_boxToVec]

/-- Hermitian unitarity of the Kac--Peterson $S$-matrix `soEvenSMatrixKP` for $r \ge 4$,
$k \ge 1$. -/
theorem soEvenSMatrixKP_orthog {r k : ℕ} (hr : 4 ≤ r) (w₁ w₂ : soEvenAlcove r k) :
    ∑ v : soEvenAlcove r k,
        soEvenSMatrixKP r k w₁ v * star (soEvenSMatrixKP r k w₂ v) =
      if w₁ = w₂ then 1 else 0 := by
  classical
  let m := soEvenModulus r k
  have hm : 0 < m := soEvenModulus_pos hr
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Wcard : ℂ := (Fintype.card (SoEvenWeyl r) : ℂ)
  have hWcard_ne : Wcard ≠ 0 := by
    have hpos : 0 < Fintype.card (SoEvenWeyl r) := by
      refine Fintype.card_pos_iff.mpr ⟨⟨1, ⟨fun _ ↦ false, by simp⟩⟩⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  -- Step 1: Rewrite the alcove sum of `soEvenWeylSum * star soEvenWeylSum` as a box sum.
  let F : (Fin r → ℤ) → ℂ := fun y ↦
    soEvenWeylSum r m (soEvenTwiceShifted r k w₁) y *
      star (soEvenWeylSum r m (soEvenTwiceShifted r k w₂) y)
  have hF_weyl : ∀ (g : SoEvenWeyl r) (y : Fin r → ℤ), F (soEvenWeylAct g y) = F y := fun g y ↦ by
    dsimp only [F]
    rw [soEvenWeylSum_weylAct, soEvenWeylSum_weylAct, star_mul']
    have hstar : star ((Equiv.Perm.sign g.1 : ℤ) : ℂ) = ((Equiv.Perm.sign g.1 : ℤ) : ℂ) := by
      simp
    have hsq : ((Equiv.Perm.sign g.1 : ℤ) : ℂ) * ((Equiv.Perm.sign g.1 : ℤ) : ℂ) = 1 := by
      exact_mod_cast (by cases Int.units_eq_one_or (Equiv.Perm.sign g.1) <;> simp_all :
        (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.1 : ℤ) = 1)
    rw [hstar]
    linear_combination (soEvenWeylSum r m (soEvenTwiceShifted r k w₁) y *
      star (soEvenWeylSum r m (soEvenTwiceShifted r k w₂) y)) * hsq
  have hF_per : ∀ y₁ y₂ : Fin r → ℤ, IsSoEvenPeriod r m (fun a ↦ y₁ a - y₂ a) → F y₁ = F y₂ :=
    fun y₁ y₂ hper ↦ by
      dsimp only [F]
      rw [soEvenWeylSum_congr_period hm (isSoEvenLattice_twiceShifted w₁) hper,
        soEvenWeylSum_congr_period hm (isSoEvenLattice_twiceShifted w₂) hper]
  have hbox_eq : Wcard * ∑ v : soEvenAlcove r k, F (soEvenTwiceShifted r k v) =
      ∑ u : SoEvenBox r m, F (soEvenBoxToVec u) := by
    have hlhs : Wcard * ∑ v : soEvenAlcove r k, F (soEvenTwiceShifted r k v) =
        ∑ p : soEvenAlcove r k × SoEvenWeyl r,
          F (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [hF_weyl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [Wcard]
    rw [hlhs]
    -- Restrict the RHS box sum to regular box elements (`F = 0` on singular elements).
    have hreg_sum : ∑ u : SoEvenBox r m, F (soEvenBoxToVec u) =
        ∑ u ∈ Finset.univ.filter (fun u : SoEvenBox r m ↦ IsSoEvenReg r m (soEvenBoxToVec u)),
          F (soEvenBoxToVec u) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : SoEvenBox r m ↦ IsSoEvenReg r m (soEvenBoxToVec u))]
      have hsing : ∑ u ∈ Finset.univ.filter
            (fun u : SoEvenBox r m ↦ ¬ IsSoEvenReg r m (soEvenBoxToVec u)),
          F (soEvenBoxToVec u) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        dsimp only [F]
        rw [soEvenWeylSum_eq_zero_of_not_reg hm (isSoEvenLattice_twiceShifted w₁)
          (Finset.mem_filter.mp hu).2, zero_mul]
      rw [hsing, add_zero]
    rw [hreg_sum]
    refine Finset.sum_bij
      (fun p _ ↦ soEvenReduceMod (by omega) hm (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1)))
      (fun p _ ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun u hu ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      -- Regularity is preserved under `soEvenReduceMod` (period shift) and `soEvenWeylAct`.
      have hper := isSoEvenPeriod_sub_reduceMod (by omega) hm
        (isSoEvenLattice_weylAct p.2 (isSoEvenLattice_twiceShifted p.1))
      intro a b hab
      have hpa := hper.1 a; have hpb := hper.1 b
      have hb := soEvenTwiceShifted_bounds hr p.1
      have hdist : ∀ c d : Fin r, c ≠ d →
          ¬ (2 * (m : ℤ)) ∣ (soEvenTwiceShifted r k p.1 c - soEvenTwiceShifted r k p.1 d) ∧
          ¬ (2 * (m : ℤ)) ∣ (soEvenTwiceShifted r k p.1 c + soEvenTwiceShifted r k p.1 d) := by
        intro c d hcd
        have hlt_ord : ∀ i j : Fin r, i < j →
            0 < soEvenTwiceShifted r k p.1 i - soEvenTwiceShifted r k p.1 j ∧
            soEvenTwiceShifted r k p.1 i - soEvenTwiceShifted r k p.1 j < 2 * (m : ℤ) ∧
            0 < soEvenTwiceShifted r k p.1 i + soEvenTwiceShifted r k p.1 j ∧
            soEvenTwiceShifted r k p.1 i + soEvenTwiceShifted r k p.1 j < 2 * (m : ℤ) :=
          fun i j hij ↦ by
            have h1 := abs_lt.mp (hb.1 i j hij)
            have hi0 : soEvenTwiceShifted r k p.1 i ≤ soEvenTwiceShifted r k p.1 ⟨0, by omega⟩ := by
              rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi | hi
              · have hfin : i = ⟨0, by omega⟩ := Fin.ext hi.symm; rw [hfin]
              · exact le_of_lt (abs_lt.mp (hb.1 ⟨0, by omega⟩ i hi)).2
            have hj1 : |soEvenTwiceShifted r k p.1 j| ≤
                soEvenTwiceShifted r k p.1 ⟨1, by omega⟩ := by
              rcases lt_trichotomy (1 : ℕ) j.1 with hj | hj | hj
              · exact le_of_lt (hb.1 ⟨1, by omega⟩ j hj)
              · have hfin : j = ⟨1, by omega⟩ := Fin.ext hj.symm
                rw [hfin, abs_of_pos]
                have h12 := hb.1 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
                have hnn := abs_nonneg (soEvenTwiceShifted r k p.1 ⟨2, by omega⟩); omega
              · omega
            have hjb := abs_le.mp hj1
            refine ⟨by linarith, by linarith [hb.2], by linarith, by linarith [hb.2]⟩
        rcases lt_or_gt_of_ne hcd with h | h
        · obtain ⟨h1, h2, h3, h4⟩ := hlt_ord c d h
          refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
          · rcases (by omega : q ≤ 0 ∨ 1 ≤ q) with hq0 | hq1 <;> nlinarith
          · rcases (by omega : q ≤ 0 ∨ 1 ≤ q) with hq0 | hq1 <;> nlinarith
        · obtain ⟨h1, h2, h3, h4⟩ := hlt_ord d c h
          refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
          · rcases (by omega : q ≤ -1 ∨ 0 ≤ q) with hq0 | hq1 <;> nlinarith
          · rcases (by omega : q ≤ 0 ∨ 1 ≤ q) with hq0 | hq1 <;> nlinarith
      have hne_g : p.2.1 a ≠ p.2.1 b := fun h ↦ hab (p.2.1.injective h)
      obtain ⟨hd1, hd2⟩ := hdist (p.2.1 a) (p.2.1 b) hne_g
      constructor
      · intro hdiv
        have h2 : (2 * (m : ℤ)) ∣ (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) a -
            soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) b) := by
          have heq : soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) a -
              soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) b =
              (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) a - soEvenBoxToVec
                (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) a) -
              (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) b - soEvenBoxToVec
                (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) b) +
              (soEvenBoxToVec (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) a -
                soEvenBoxToVec (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) b) := by ring
          rw [heq]; exact dvd_add (dvd_sub hpa hpb) hdiv
        simp only [soEvenWeylAct_apply] at h2
        cases ha_s : p.2.2.1 a <;> cases hb_s : p.2.2.1 b <;>
          simp only [ha_s, hb_s, boolSign_false, boolSign_true, one_mul, neg_mul] at h2
        · exact hd1 h2
        · exact hd2 (by simpa [sub_neg_eq_add] using h2)
        · exact hd2 (dvd_neg.mp (by convert h2 using 1; ring))
        · exact hd1 (dvd_neg.mp (by convert h2 using 1; ring))
      · intro hdiv
        have h2 : (2 * (m : ℤ)) ∣ (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) a +
            soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) b) := by
          have heq : soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) a +
              soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) b =
              (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) a - soEvenBoxToVec
                (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) a) +
              (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1) b - soEvenBoxToVec
                (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) b) +
              (soEvenBoxToVec (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) a +
                soEvenBoxToVec (soEvenReduceMod (by omega) hm
                  (soEvenWeylAct p.2 (soEvenTwiceShifted r k p.1))) b) := by ring
          rw [heq]; exact dvd_add (dvd_add hpa hpb) hdiv
        simp only [soEvenWeylAct_apply] at h2
        cases ha_s : p.2.2.1 a <;> cases hb_s : p.2.2.1 b <;>
          simp only [ha_s, hb_s, boolSign_false, boolSign_true, one_mul, neg_mul] at h2
        · exact hd2 h2
        · exact hd1 (by simpa [sub_eq_add_neg] using h2)
        · exact hd1 (dvd_neg.mp (by convert h2 using 1; ring))
        · exact hd2 (dvd_neg.mp (by convert h2 using 1; ring))
    · have hp1 := isSoEvenPeriod_sub_reduceMod (by omega) hm
        (isSoEvenLattice_weylAct p₁.2 (isSoEvenLattice_twiceShifted p₁.1))
      have hp2 := isSoEvenPeriod_sub_reduceMod (by omega) hm
        (isSoEvenLattice_weylAct p₂.2 (isSoEvenLattice_twiceShifted p₂.1))
      rw [heq] at hp1
      have hsub := isSoEvenPeriod_sub hm hp1 hp2
      have hdiff : (fun a ↦ soEvenWeylAct p₁.2 (soEvenTwiceShifted r k p₁.1) a -
            soEvenWeylAct p₂.2 (soEvenTwiceShifted r k p₂.1) a) =
          fun a ↦ (soEvenWeylAct p₁.2 (soEvenTwiceShifted r k p₁.1) a -
              soEvenBoxToVec (soEvenReduceMod (by omega) hm
                (soEvenWeylAct p₂.2 (soEvenTwiceShifted r k p₂.1))) a) -
            (soEvenWeylAct p₂.2 (soEvenTwiceShifted r k p₂.1) a -
              soEvenBoxToVec (soEvenReduceMod (by omega) hm
                (soEvenWeylAct p₂.2 (soEvenTwiceShifted r k p₂.1))) a) := by
        ext a; ring
      rw [← hdiff] at hsub
      obtain ⟨hv, hg⟩ := soEvenAlcove_weyl_injective_mod_period hr hsub
      exact Prod.ext hv hg
    · obtain ⟨v, g, hvg⟩ := soEvenAlcove_weyl_surjective_reg hr u (Finset.mem_filter.mp hu).2
      exact ⟨⟨v, g⟩, Finset.mem_univ _, hvg⟩
    · exact hF_per _ _ (isSoEvenPeriod_sub_reduceMod (by omega) hm
        (isSoEvenLattice_weylAct p.2 (isSoEvenLattice_twiceShifted p.1)))
  -- Step 2: Evaluate the box sum by expanding `soEvenWeylSum` and using `sum_soEvenBox_exp`.
  have hbox_eval : ∑ u : SoEvenBox r m, F (soEvenBoxToVec u) =
      if w₁ = w₂ then Wcard * (4 * (m : ℂ) ^ r) else 0 := by
    have hexpand : ∀ u : SoEvenBox r m, F (soEvenBoxToVec u) =
        ∑ g₁ : SoEvenWeyl r, ∑ g₂ : SoEvenWeyl r,
          ((Equiv.Perm.sign g₁.1 : ℤ) : ℂ) * ((Equiv.Perm.sign g₂.1 : ℤ) : ℂ) *
            Complex.exp (Complex.I * Real.pi *
              (∑ a : Fin r, ((soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a -
                soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℤ) : ℂ) *
                (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ))) := fun u ↦ by
      dsimp only [F]; rw [soEvenWeylSum_def, soEvenWeylSum_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]
      simp only [map_intCast]
      have hconj : starRingEnd ℂ (-Complex.I * Real.pi *
            (∑ a : Fin r, (soEvenTwiceShifted r k w₂ a : ℂ) * (boolSign (g₂.2.1 a) : ℂ) *
              (soEvenBoxToVec u (g₂.1 a) : ℂ)) / (2 * (m : ℂ))) =
          Complex.I * Real.pi *
            (∑ a : Fin r, (soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a : ℂ) *
              (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ)) := by
        have h1 : ∑ a : Fin r, (soEvenTwiceShifted r k w₂ a : ℂ) * (boolSign (g₂.2.1 a) : ℂ) *
              (soEvenBoxToVec u (g₂.1 a) : ℂ) =
            ∑ a : Fin r, (soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a : ℂ) *
              (soEvenBoxToVec u a : ℂ) := by
          simpa [soEvenWeylAct_apply, mul_assoc] using
            sum_mul_soEvenWeylAct g₂ (soEvenTwiceShifted r k w₂) (soEvenBoxToVec u)
        rw [h1]
        simp only [map_div₀, map_mul, map_neg, map_sum, Complex.conj_I, Complex.conj_ofReal,
          map_intCast, map_ofNat, map_natCast, neg_neg]
      have h1_adj : ∑ a : Fin r, (soEvenTwiceShifted r k w₁ a : ℂ) * (boolSign (g₁.2.1 a) : ℂ) *
            (soEvenBoxToVec u (g₁.1 a) : ℂ) =
          ∑ a : Fin r, (soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℂ) *
            (soEvenBoxToVec u a : ℂ) := by
        simpa [soEvenWeylAct_apply, mul_assoc] using
          sum_mul_soEvenWeylAct g₁ (soEvenTwiceShifted r k w₁) (soEvenBoxToVec u)
      rw [hconj, h1_adj]
      have hexp_mul :
          Complex.exp (-Complex.I * Real.pi *
            (∑ a : Fin r, (soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℂ) *
              (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ))) *
          Complex.exp (Complex.I * Real.pi *
            (∑ a : Fin r, (soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a : ℂ) *
              (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ))) =
          Complex.exp (Complex.I * Real.pi *
            (∑ a : Fin r, ((soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a -
              soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℤ) : ℂ) *
              (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ))) := by
        rw [← Complex.exp_add]; congr 1
        have hdiff : ∑ a : Fin r, ((soEvenWeylAct (soEvenWeylInv g₂)
              (soEvenTwiceShifted r k w₂) a -
              soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℤ) : ℂ) *
              (soEvenBoxToVec u a : ℂ) =
            ∑ a : Fin r, (soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a : ℂ) *
              (soEvenBoxToVec u a : ℂ) -
            ∑ a : Fin r, (soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℂ) *
              (soEvenBoxToVec u a : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
        rw [hdiff]; ring
      rw [mul_mul_mul_comm, hexp_mul]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ g₁ : SoEvenWeyl r,
        ∑ u : SoEvenBox r m, ∑ g₂ : SoEvenWeyl r,
          ((Equiv.Perm.sign g₁.1 : ℤ) : ℂ) * ((Equiv.Perm.sign g₂.1 : ℤ) : ℂ) *
            Complex.exp (Complex.I * Real.pi *
              (∑ a : Fin r, ((soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a -
                soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℤ) : ℂ) *
                (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ))) =
        if w₁ = w₂ then (4 * (m : ℂ) ^ r) else 0 := fun g₁ ↦ by
      rw [Finset.sum_comm]
      have hterm : ∀ g₂ : SoEvenWeyl r,
          ∑ u : SoEvenBox r m,
            ((Equiv.Perm.sign g₁.1 : ℤ) : ℂ) * ((Equiv.Perm.sign g₂.1 : ℤ) : ℂ) *
              Complex.exp (Complex.I * Real.pi *
                (∑ a : Fin r, ((soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a -
                  soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a : ℤ) : ℂ) *
                  (soEvenBoxToVec u a : ℂ)) / (2 * (m : ℂ))) =
          if w₁ = w₂ ∧ g₂ = g₁ then (4 * (m : ℂ) ^ r) else 0 := fun g₂ ↦ by
        rw [← Finset.mul_sum]
        have hlat : IsSoEvenLattice r (fun a ↦
            soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a -
            soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a) := fun a b ↦ by
          have h1 :=
            isSoEvenLattice_weylAct (soEvenWeylInv g₂) (isSoEvenLattice_twiceShifted w₂) a b
          have h2 :=
            isSoEvenLattice_weylAct (soEvenWeylInv g₁) (isSoEvenLattice_twiceShifted w₁) a b
          dsimp only; omega
        rw [sum_soEvenBox_exp (by omega) hm hlat]
        have hiff : IsSoEvenPeriod r m (fun a ↦
              soEvenWeylAct (soEvenWeylInv g₂) (soEvenTwiceShifted r k w₂) a -
              soEvenWeylAct (soEvenWeylInv g₁) (soEvenTwiceShifted r k w₁) a) ↔
            w₁ = w₂ ∧ g₂ = g₁ := by
          constructor
          · intro hp
            obtain ⟨hw, hg⟩ := soEvenAlcove_weyl_injective_mod_period hr hp
            have hg_eq : g₂ = g₁ := by
              have hinv := congrArg soEvenWeylInv hg
              have hinv_inv : ∀ g : SoEvenWeyl r, soEvenWeylInv (soEvenWeylInv g) = g := fun g ↦ by
                apply Prod.ext
                · simp only [soEvenWeylInv_fst, inv_inv]
                · apply Subtype.ext; ext a
                  simp only [soEvenWeylInv_snd, soEvenWeylInv_fst, Equiv.Perm.inv_def,
                    Equiv.apply_symm_apply]
              simpa [hinv_inv] using hinv
            exact ⟨hw.symm, hg_eq⟩
          · rintro ⟨rfl, rfl⟩
            simp only [sub_self]
            exact ⟨fun _ ↦ dvd_zero _, by simp⟩
        simp only [hiff]
        split_ifs with h1
        · obtain ⟨_, hg⟩ := h1
          rw [hg]
          have hsq : ((Equiv.Perm.sign g₁.1 : ℤ) : ℂ) * ((Equiv.Perm.sign g₁.1 : ℤ) : ℂ) = 1 := by
            exact_mod_cast (by cases Int.units_eq_one_or (Equiv.Perm.sign g₁.1) <;> simp_all :
              (Equiv.Perm.sign g₁.1 : ℤ) * (Equiv.Perm.sign g₁.1 : ℤ) = 1)
          rw [← mul_assoc, hsq, one_mul]
        · ring
      simp_rw [hterm]
      split_ifs with hw
      · simp [hw]
      · simp [hw]
    simp_rw [hinner]
    split_ifs <;> simp [Wcard]
  have hweyl_orthog : ∑ v : soEvenAlcove r k, F (soEvenTwiceShifted r k v) =
      if w₁ = w₂ then (4 * (m : ℂ) ^ r) else 0 := by
    apply mul_left_cancel₀ hWcard_ne
    rw [hbox_eq, hbox_eval]
    split_ifs <;> ring
  -- Step 3: Multiply by `|prefactor|^2 = 1 / (4 * m ^ r)`.
  have hpref_sq : (Complex.I ^ (r * (r - 1)) / (2 * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) *
      star (Complex.I ^ (r * (r - 1)) / (2 * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) =
      (4 * (m : ℂ) ^ r)⁻¹ := by
    have hI : Complex.I ^ (r * (r - 1)) * star (Complex.I ^ (r * (r - 1))) = 1 := by
      rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
      have h1 : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
      rw [h1, one_pow]
    have hpow_r : ((m : ℝ) ^ ((r : ℝ) / 2)) * ((m : ℝ) ^ ((r : ℝ) / 2)) = (m : ℝ) ^ r := by
      rw [← Real.rpow_add hm_real, add_halves, Real.rpow_natCast]
    have hpow_C : (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) =
        (m : ℂ) ^ r := by
      exact_mod_cast hpow_r
    have hm_r_ne : (m : ℂ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hm.ne')
    have hden_ne : (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hm_real _).ne'
    have hstar_den : star (2 * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)) =
        2 * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) := by simp
    rw [star_div₀, hstar_den]
    have h1 : (Complex.I ^ (r * (r - 1)) / (2 * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) *
        (star (Complex.I ^ (r * (r - 1))) / (2 * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) =
        (Complex.I ^ (r * (r - 1)) * star (Complex.I ^ (r * (r - 1)))) /
          (4 * ((((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ) * (((m : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) := by
      field_simp [hden_ne]; ring
    rw [h1, hI, hpow_C, one_div]
  have hsum_eq : ∑ v : soEvenAlcove r k,
        soEvenSMatrixKP r k w₁ v * star (soEvenSMatrixKP r k w₂ v) =
      (4 * (m : ℂ) ^ r)⁻¹ * ∑ v : soEvenAlcove r k, F (soEvenTwiceShifted r k v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [soEvenSMatrixKP_eq_weylSum hr w₁ v, soEvenSMatrixKP_eq_weylSum hr w₂ v, star_mul']
    dsimp only [F, m]
    calc _ = ((Complex.I ^ (r * (r - 1)) /
            (2 * (((soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ))) *
          star (Complex.I ^ (r * (r - 1)) /
            (2 * (((soEvenModulus r k : ℝ) ^ ((r : ℝ) / 2) : ℝ) : ℂ)))) *
          (soEvenWeylSum r (soEvenModulus r k) (soEvenTwiceShifted r k w₁)
              (soEvenTwiceShifted r k v) *
            star (soEvenWeylSum r (soEvenModulus r k) (soEvenTwiceShifted r k w₂)
              (soEvenTwiceShifted r k v))) := by ring
      _ = _ := by rw [hpref_sq]
  rw [hsum_eq, hweyl_orthog]
  have h4mr_ne : (4 * (m : ℂ) ^ r) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero r (Nat.cast_ne_zero.mpr hm.ne'))
  split_ifs
  · exact inv_mul_cancel₀ h4mr_ne
  · simp

/-- Unnormalized global dimension identity:
`∑ v, (soEvenSMatrix r k 0 v) ^ 2 = (soEvenSMatrixKP r k 0 0)⁻¹ ^ 2`. -/
theorem soEvenSMatrix_orthog {r k : ℕ} (hr : 4 ≤ r) (w₁ w₂ : soEvenAlcove r k) :
    ∑ v : soEvenAlcove r k,
        star (soEvenSMatrix r k w₁ v) * soEvenSMatrix r k w₂ v =
      if w₁ = w₂ then
        ∑ u : soEvenAlcove r k, soEvenSMatrix r k (soEvenUnit r k) u *
          star (soEvenSMatrix r k (soEvenUnit r k) u)
      else 0 := by
  obtain ⟨d₀, hd₀, h0⟩ := soEvenSMatrixKP_unit_left_eq_real_pos hr (soEvenUnit r k)
  have hd0C : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd₀.ne'
  have hS0 : soEvenSMatrixKP r k (soEvenUnit r k) (soEvenUnit r k) = (d₀ : ℂ) := h0
  have hstar_d0 : star (d₀ : ℂ) = (d₀ : ℂ) := by simp
  have hlhs : ∑ v : soEvenAlcove r k,
        star (soEvenSMatrix r k w₁ v) * soEvenSMatrix r k w₂ v =
      ((d₀ : ℂ) * (d₀ : ℂ))⁻¹ *
        ∑ v : soEvenAlcove r k,
          soEvenSMatrixKP r k w₂ v * star (soEvenSMatrixKP r k w₁ v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [soEvenSMatrix_def, soEvenSMatrix_def, hS0, star_div₀, hstar_d0]
    field_simp [hd0C]
  have hrhs_unit : ∑ u : soEvenAlcove r k, soEvenSMatrix r k (soEvenUnit r k) u *
        star (soEvenSMatrix r k (soEvenUnit r k) u) = ((d₀ : ℂ) * (d₀ : ℂ))⁻¹ := by
    have h1 : ∑ u : soEvenAlcove r k, soEvenSMatrix r k (soEvenUnit r k) u *
          star (soEvenSMatrix r k (soEvenUnit r k) u) =
        ((d₀ : ℂ) * (d₀ : ℂ))⁻¹ *
          ∑ u : soEvenAlcove r k, soEvenSMatrixKP r k (soEvenUnit r k) u *
            star (soEvenSMatrixKP r k (soEvenUnit r k) u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [soEvenSMatrix_def, hS0, star_div₀, hstar_d0]
      field_simp [hd0C]
    rw [h1, soEvenSMatrixKP_orthog hr (soEvenUnit r k) (soEvenUnit r k)]
    simp
  rw [hlhs, hrhs_unit, soEvenSMatrixKP_orthog hr w₂ w₁]
  by_cases h : w₁ = w₂
  · simp [h]
  · simp [h, Ne.symm h]

end CategoryTheory

