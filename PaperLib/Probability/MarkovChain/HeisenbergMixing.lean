module

public import PaperLib.Probability.MarkovChain.ModerateGrowthMixing
public import Mathlib.Data.ZMod.Basic

/-!
# The Finite Heisenberg Group $H_3(n)$ and $\Theta(n^2)$ Mixing

Instantiation of the Diaconis–Saloff-Coste moderate-growth mixing theorem on the discrete
$3 \times 3$ unitriangular Heisenberg group $H_3(n)$ over $\mathbb{Z}/n\mathbb{Z}$, establishing
cubic volume growth, $(1000, 3)$-moderate growth, and matching $\Theta(n^2)$ upper and lower
total-variation mixing bounds without cutoff.

## Main declarations

- `Heisenberg3`, `heisenberg3Equiv`, `card_heisenberg3`: finite Heisenberg group $H_3(n)$ of
  order $n^3$.
- `heisenbergX`, `heisenbergY`, `heisenbergGen`, `heisenbergWalkDist`,
  `isProbDist_heisenbergWalkDist`, `isErgodicWalk_heisenbergWalkDist`: canonical symmetric
  generating set $S_n = \{1, x, x^{-1}, y, y^{-1}\}$ and uniform random-walk distribution.
- `heisenberg3_diameter_ge`, `heisenberg3_diameter_le`, `heisenberg3_volume_lower`,
  `heisenberg3_hasModerateGrowth`: Cayley diameter bounds $n - 1 \le \Delta(S_n) \le 3n - 1$,
  cubic volume growth $V(k) \ge k^3 / 125$, and $(1000, 3)$-moderate growth.
- `heisenberg3_tvDistVec_le`, `heisenberg3_tvDistVec_ge`: matching $O(n^2)$ upper and
  $\Omega(n^2)$ lower total-variation mixing bounds.
- `witness_heisenberg3_two`, `witness_heisenberg3_three`: concrete non-vacuity and
  non-commutativity witnesses.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. The finite Heisenberg group $H_3(n)$ and $\Theta(n^2)$ mixing -/

section HeisenbergGroup

/-- The finite $3 \times 3$ unitriangular Heisenberg group $H_3(n)$ over $\mathbb{Z}/n\mathbb{Z}$,
representing $\begin{pmatrix} 1 & a & b \\ 0 & 1 & c \\ 0 & 0 & 1 \end{pmatrix}$. -/
@[ext] structure Heisenberg3 (n : ℕ) where
  /-- Superdiagonal $(1, 2)$ coordinate $a \in \mathbb{Z}/n\mathbb{Z}$. -/
  a : ZMod n
  /-- Corner $(1, 3)$ central coordinate $b \in \mathbb{Z}/n\mathbb{Z}$. -/
  b : ZMod n
  /-- Superdiagonal $(2, 3)$ coordinate $c \in \mathbb{Z}/n\mathbb{Z}$. -/
  c : ZMod n
  deriving DecidableEq

instance (n : ℕ) : One (Heisenberg3 n) := ⟨⟨0, 0, 0⟩⟩

instance (n : ℕ) : Mul (Heisenberg3 n) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b + x.a * y.c, x.c + y.c⟩⟩

instance (n : ℕ) : Inv (Heisenberg3 n) := ⟨fun x ↦ ⟨-x.a, -x.b + x.a * x.c, -x.c⟩⟩

@[simp] lemma heisenberg3_one_a (n : ℕ) : (1 : Heisenberg3 n).a = 0 := rfl

@[simp] lemma heisenberg3_one_b (n : ℕ) : (1 : Heisenberg3 n).b = 0 := rfl

@[simp] lemma heisenberg3_one_c (n : ℕ) : (1 : Heisenberg3 n).c = 0 := rfl

@[simp] lemma heisenberg3_mul_a {n : ℕ} (x y : Heisenberg3 n) : (x * y).a = x.a + y.a := rfl

@[simp] lemma heisenberg3_mul_b {n : ℕ} (x y : Heisenberg3 n) :
    (x * y).b = x.b + y.b + x.a * y.c := rfl

@[simp] lemma heisenberg3_mul_c {n : ℕ} (x y : Heisenberg3 n) : (x * y).c = x.c + y.c := rfl

@[simp] lemma heisenberg3_inv_a {n : ℕ} (x : Heisenberg3 n) : x⁻¹.a = -x.a := rfl

@[simp] lemma heisenberg3_inv_b {n : ℕ} (x : Heisenberg3 n) : x⁻¹.b = -x.b + x.a * x.c := rfl

@[simp] lemma heisenberg3_inv_c {n : ℕ} (x : Heisenberg3 n) : x⁻¹.c = -x.c := rfl

instance (n : ℕ) : Group (Heisenberg3 n) where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp

/-- Equivalence between `Heisenberg3 n` and `ZMod n × ZMod n × ZMod n`. -/
def heisenberg3Equiv (n : ℕ) : Heisenberg3 n ≃ ZMod n × ZMod n × ZMod n where
  toFun g := (g.a, g.b, g.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

instance (n : ℕ) [NeZero n] : Fintype (Heisenberg3 n) :=
  Fintype.ofEquiv _ (heisenberg3Equiv n).symm

/-- Order of the finite Heisenberg group: $|H_3(n)| = n^3$. -/
theorem card_heisenberg3 (n : ℕ) [NeZero n] : Fintype.card (Heisenberg3 n) = n ^ 3 := by
  rw [Fintype.card_congr (heisenberg3Equiv n), Fintype.card_prod, Fintype.card_prod,
    ZMod.card, pow_three]

/-- First canonical generator $x = (1, 0, 0)$ of $H_3(n)$. -/
def heisenbergX (n : ℕ) : Heisenberg3 n := ⟨1, 0, 0⟩

/-- Second canonical generator $y = (0, 0, 1)$ of $H_3(n)$. -/
def heisenbergY (n : ℕ) : Heisenberg3 n := ⟨0, 0, 1⟩

lemma heisenbergX_pow (n k : ℕ) : (heisenbergX n) ^ k = ⟨(k : ZMod n), 0, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [heisenbergX]

lemma heisenbergY_pow (n k : ℕ) : (heisenbergY n) ^ k = ⟨0, 0, (k : ZMod n)⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [heisenbergY]

/-- Symmetric generating set $S_n = \{1, x, x^{-1}, y, y^{-1}\} \subseteq H_3(n)$. -/
def heisenbergGen (n : ℕ) : Finset (Heisenberg3 n) :=
  {1, heisenbergX n, (heisenbergX n)⁻¹, heisenbergY n, (heisenbergY n)⁻¹}

lemma one_mem_heisenbergGen (n : ℕ) : (1 : Heisenberg3 n) ∈ heisenbergGen n := by
  simp [heisenbergGen]

lemma heisenbergX_mem_heisenbergGen (n : ℕ) : heisenbergX n ∈ heisenbergGen n := by
  simp [heisenbergGen]

lemma heisenbergY_mem_heisenbergGen (n : ℕ) : heisenbergY n ∈ heisenbergGen n := by
  simp [heisenbergGen]

lemma heisenbergGen_symm (n : ℕ) {s : Heisenberg3 n} (hs : s ∈ heisenbergGen n) :
    s⁻¹ ∈ heisenbergGen n := by
  simp only [heisenbergGen, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp

lemma card_heisenbergGen_le_five (n : ℕ) : (heisenbergGen n).card ≤ 5 := by
  dsimp [heisenbergGen]
  exact (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le ..).trans (by simp)

/-- Uniform symmetric random-walk step distribution on `heisenbergGen n`. -/
noncomputable def heisenbergWalkDist (n : ℕ) : Heisenberg3 n → ℝ :=
  fun g ↦ if g ∈ heisenbergGen n then ((heisenbergGen n).card : ℝ)⁻¹ else 0

lemma heisenbergWalkDist_def (n : ℕ) :
    heisenbergWalkDist n = fun g ↦
      if g ∈ heisenbergGen n then ((heisenbergGen n).card : ℝ)⁻¹ else 0 := rfl

/-- `heisenbergWalkDist n` is a probability distribution on `Heisenberg3 n`. -/
theorem isProbDist_heisenbergWalkDist (n : ℕ) [NeZero n] :
    IsProbDist (heisenbergWalkDist n) := by
  have hpos : 0 < (heisenbergGen n).card := Finset.card_pos.mpr ⟨1, one_mem_heisenbergGen n⟩
  rw [isProbDist_iff]
  refine ⟨fun g ↦ by dsimp [heisenbergWalkDist]; split_ifs <;> positivity, ?_⟩
  simp only [heisenbergWalkDist, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')

lemma heisenbergWalkDist_symm (n : ℕ) (s : Heisenberg3 n) :
    heisenbergWalkDist n s⁻¹ = heisenbergWalkDist n s := by
  dsimp [heisenbergWalkDist]
  by_cases hs : s ∈ heisenbergGen n
  · rw [ite_eq_left (heisenbergGen_symm n hs), ite_eq_left hs]
  · rw [ite_eq_right (fun hi ↦ hs (inv_inv s ▸ heisenbergGen_symm n hi)), ite_eq_right hs]

lemma walkSupport_heisenbergWalkDist (n : ℕ) [NeZero n] :
    walkSupport (heisenbergWalkDist n) = heisenbergGen n := by
  have hpos : 0 < (heisenbergGen n).card := Finset.card_pos.mpr ⟨1, one_mem_heisenbergGen n⟩
  ext g; rw [mem_walkSupport_iff, heisenbergWalkDist]
  by_cases hg : g ∈ heisenbergGen n
  · simp [hg, inv_pos, Nat.cast_pos.mpr hpos]
  · simp [hg]

lemma heisenbergWalkDist_ge_one_fifth (n : ℕ) {s : Heisenberg3 n} (hs : s ∈ heisenbergGen n) :
    (1 / 5 : ℝ) ≤ heisenbergWalkDist n s := by
  rw [heisenbergWalkDist, ite_eq_left hs, one_div]
  have hpos : (0 : ℝ) < (heisenbergGen n).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_heisenbergGen n⟩)
  exact inv_anti₀ hpos (Nat.cast_le.mpr (card_heisenbergGen_le_five n))

/-- Explicit staircase embedding $(\mathrm{Fin}\,m)^3 \hookrightarrow S^{3m - 1} \subseteq H_3(n)$:
$(u, v, w) \mapsto x^u y x^{m - u} y^v x^w = (m + w,\, u + m v,\, v + 1)$. -/
private def heisenbergStaircase (n m : ℕ) (p : Fin m × Fin m × Fin m) : Heisenberg3 n :=
  (heisenbergX n) ^ p.1.1 * heisenbergY n * (heisenbergX n) ^ (m - p.1.1) *
    (heisenbergY n) ^ p.2.1.1 * (heisenbergX n) ^ p.2.2.1

private lemma heisenbergStaircase_coords (n m : ℕ) (p : Fin m × Fin m × Fin m) :
    heisenbergStaircase n m p =
      ⟨((m + p.2.2.1 : ℕ) : ZMod n),
        ((p.1.1 + m * p.2.1.1 : ℕ) : ZMod n),
        ((p.2.1.1 + 1 : ℕ) : ZMod n)⟩ := by
  rw [heisenbergStaircase, heisenbergX_pow, heisenbergX_pow, heisenbergX_pow, heisenbergY_pow]
  ext <;> simp only [heisenbergY, heisenberg3_mul_a, heisenberg3_mul_b, heisenberg3_mul_c,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  · simp
  · simp
  · ring

private lemma heisenbergStaircase_injective {n m : ℕ} (hmn : m ≤ n) :
    Function.Injective (heisenbergStaircase n m) := by
  intro p q hpq
  rw [heisenbergStaircase_coords, heisenbergStaircase_coords] at hpq
  have hc := congrArg Heisenberg3.c hpq; push_cast at hc
  have hv : p.2.1 = q.2.1 := Fin.ext <| by
    have h1 := congrArg ZMod.val (add_right_cancel hc)
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.2.1.2 hmn),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le q.2.1.2 hmn)] at h1
  have hb := congrArg Heisenberg3.b hpq; rw [hv] at hb; push_cast at hb
  have hu : p.1 = q.1 := Fin.ext <| by
    have h1 := congrArg ZMod.val (add_right_cancel hb)
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.1.2 hmn),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le q.1.2 hmn)] at h1
  have ha := congrArg Heisenberg3.a hpq; push_cast at ha
  have hw : p.2.2 = q.2.2 := Fin.ext <| by
    have h1 := congrArg ZMod.val (add_left_cancel ha)
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.2.2.2 hmn),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le q.2.2.2 hmn)] at h1
  rcases p with ⟨p1, p2, p3⟩; rcases q with ⟨q1, q2, q3⟩; dsimp at hu hv hw; rw [hu, hv, hw]

private lemma heisenbergStaircase_mem_cayleyPow (n m : ℕ) (p : Fin m × Fin m × Fin m) :
    heisenbergStaircase n m p ∈ cayleyPow (heisenbergGen n) (3 * m - 1) := by
  have hmem := mul_mem_cayleyPow_add (mul_mem_cayleyPow_add (mul_mem_cayleyPow_add
    (mul_mem_cayleyPow_add (pow_mem_cayleyPow (heisenbergX_mem_heisenbergGen n) p.1.1)
      (by rw [cayleyPow_one]; exact heisenbergY_mem_heisenbergGen n))
    (pow_mem_cayleyPow (heisenbergX_mem_heisenbergGen n) (m - p.1.1)))
    (pow_mem_cayleyPow (heisenbergY_mem_heisenbergGen n) p.2.1.1))
    (pow_mem_cayleyPow (heisenbergX_mem_heisenbergGen n) p.2.2.1)
  have hlen : p.1.1 + 1 + (m - p.1.1) + p.2.1.1 + p.2.2.1 ≤ 3 * m - 1 := by
    have := p.1.2; have := p.2.1.2; have := p.2.2.2; omega
  exact cayleyPow_mono (one_mem_heisenbergGen n) hlen hmem

private lemma heisenbergPow_univ (n : ℕ) [NeZero n] :
    cayleyPow (heisenbergGen n) (3 * n - 1) = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  have hinj := heisenbergStaircase_injective (n := n) (m := n) (le_refl n)
  have hsub : Finset.univ.image (heisenbergStaircase n n) ⊆
      cayleyPow (heisenbergGen n) (3 * n - 1) := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨p, -, rfl⟩
    exact heisenbergStaircase_mem_cayleyPow n n p
  calc Finset.univ.card = Fintype.card (Heisenberg3 n) := Finset.card_univ
    _ = n ^ 3 := card_heisenberg3 n
    _ = (Finset.univ.image (heisenbergStaircase n n)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; simp [pow_three]
    _ ≤ (cayleyPow (heisenbergGen n) (3 * n - 1)).card := Finset.card_le_card hsub

/-- `heisenbergGen n` generates the entire finite Heisenberg group $H_3(n)$. -/
theorem heisenberg3_closure_eq_top (n : ℕ) [NeZero n] :
    Subgroup.closure (heisenbergGen n : Set (Heisenberg3 n)) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ cayleyPow_subset_closure (heisenbergGen n) (3 * n - 1)
    (by rw [heisenbergPow_univ n]; exact Finset.mem_univ g)

/-- The canonical symmetric random walk on $H_3(n)$ is ergodic for every $n \ge 1$. -/
theorem isErgodicWalk_heisenbergWalkDist (n : ℕ) [NeZero n] :
    IsErgodicWalk (heisenbergWalkDist n) :=
  isErgodicWalk_of_one_mem_walkSupport (isProbDist_heisenbergWalkDist n)
    (by rw [walkSupport_heisenbergWalkDist]; exact one_mem_heisenbergGen n)
    (by rw [walkSupport_heisenbergWalkDist]; exact heisenberg3_closure_eq_top n)

/-- Diameter upper bound on $H_3(n)$: $\Delta(S_n) \le 3n - 1$. -/
theorem heisenberg3_diameter_le (n : ℕ) [NeZero n] :
    cayleyDiameter (heisenbergGen n) ≤ 3 * n - 1 :=
  Nat.sInf_le (s := {k | cayleyPow (heisenbergGen n) k = Finset.univ}) (heisenbergPow_univ n)

private def zmodLeeNorm {n : ℕ} (a : ZMod n) : ℕ := min a.val (n - a.val)

private lemma zmodLeeNorm_add_one_le {n : ℕ} [NeZero n] (a : ZMod n) :
    zmodLeeNorm (a + 1) ≤ zmodLeeNorm a + 1 := by
  have hn : 0 < n := NeZero.pos n; have ha : a.val < n := ZMod.val_lt a
  by_cases h1 : n = 1
  · subst h1; dsimp [zmodLeeNorm]; have hb : (a + 1).val < 1 := ZMod.val_lt _; omega
  · have hval : (a + 1).val = (a.val + 1) % n := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega)]
    dsimp [zmodLeeNorm]; rw [hval]
    by_cases hlast : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · rw [show a.val + 1 = n by omega, Nat.mod_self]; omega

private lemma zmodLeeNorm_neg_eq {n : ℕ} [NeZero n] (a : ZMod n) :
    zmodLeeNorm (-a) = zmodLeeNorm a := by
  have ha : a.val < n := ZMod.val_lt a
  by_cases h0 : a = 0
  · subst h0; simp [zmodLeeNorm]
  · dsimp [zmodLeeNorm]; rw [ZMod.neg_val, ite_eq_right h0, Nat.sub_sub_self ha.le, min_comm]

private lemma zmodLeeNorm_sub_one_le {n : ℕ} [NeZero n] (a : ZMod n) :
    zmodLeeNorm (a - 1) ≤ zmodLeeNorm a + 1 := by
  rw [← zmodLeeNorm_neg_eq (a - 1), ← zmodLeeNorm_neg_eq a, show -(a - 1) = -a + 1 by ring]
  exact zmodLeeNorm_add_one_le (-a)

/-- Diameter lower bound on $H_3(n)$: $\Delta(S_n) \ge n - 1$ for every $n \ge 1$. -/
theorem heisenberg3_diameter_ge (n : ℕ) [NeZero n] :
    n - 1 ≤ cayleyDiameter (heisenbergGen n) := by
  have hlee : ∀ k : ℕ, ∀ g ∈ cayleyPow (heisenbergGen n) k,
      zmodLeeNorm g.a + zmodLeeNorm g.c ≤ k := by
    intro k; induction k with
    | zero =>
      intro g hg; simp only [cayleyPow_zero, Finset.mem_singleton] at hg; subst hg
      simp [zmodLeeNorm]
    | succ k ih =>
      intro g hg; rcases (mem_cayleyPow_succ_iff _ k g).mp hg with ⟨s, hs, y, hy, rfl⟩
      have hiy := ih y hy
      simp only [heisenbergGen, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · simp only [one_mul]; omega
      · have h1 := zmodLeeNorm_add_one_le y.a
        simp only [heisenbergX, heisenberg3_mul_a, heisenberg3_mul_c, zero_add]
        rw [add_comm (1 : ZMod n) y.a]; omega
      · have h1 := zmodLeeNorm_sub_one_le y.a
        simp only [heisenbergX, heisenberg3_inv_a, heisenberg3_inv_c, heisenberg3_mul_a,
          heisenberg3_mul_c, neg_zero, zero_add]
        rw [show (-1 : ZMod n) + y.a = y.a - 1 by ring]; omega
      · have h1 := zmodLeeNorm_add_one_le y.c
        simp only [heisenbergY, heisenberg3_mul_a, heisenberg3_mul_c, zero_add]
        rw [add_comm (1 : ZMod n) y.c]; omega
      · have h1 := zmodLeeNorm_sub_one_le y.c
        simp only [heisenbergY, heisenberg3_inv_a, heisenberg3_inv_c, heisenberg3_mul_a,
          heisenberg3_mul_c, neg_zero, zero_add]
        rw [show (-1 : ZMod n) + y.c = y.c - 1 by ring]; omega
  let g₀ : Heisenberg3 n := ⟨((n / 2 : ℕ) : ZMod n), 0, ((n / 2 : ℕ) : ZMod n)⟩
  have hbound := hlee (cayleyDiameter (heisenbergGen n)) g₀ <| by
    rw [cayleyPow_cayleyDiameter_eq_univ (one_mem_heisenbergGen n) (heisenberg3_closure_eq_top n)]
    exact Finset.mem_univ g₀
  have hnorm : zmodLeeNorm ((n / 2 : ℕ) : ZMod n) = n / 2 := by
    dsimp [zmodLeeNorm]
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos n) (by norm_num))]; omega
  dsimp [g₀] at hbound; rw [hnorm] at hbound; omega

/-- Cubic volume lower bound on $H_3(n)$: $V(k) \ge k^3 / 125$ for all $1 \le k \le 3n$. -/
theorem heisenberg3_volume_lower (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk3n : k ≤ 3 * n) :
    (k : ℝ) ^ 3 / 125 ≤ (cayleyGrowth (heisenbergGen n) k : ℝ) := by
  by_cases hk3 : k < 3
  · have hV1 : (1 : ℝ) ≤ cayleyGrowth (heisenbergGen n) k := Nat.one_le_cast.mpr <|
      Finset.card_pos.mpr ⟨1, one_mem_cayleyPow (one_mem_heisenbergGen n) k⟩
    have hk_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  · push Not at hk3; set m : ℕ := k / 3
    have hinj := heisenbergStaircase_injective (n := n) (m := m) (by omega)
    have hsub : Finset.univ.image (heisenbergStaircase n m) ⊆ cayleyPow (heisenbergGen n) k := by
      intro g hg; rcases Finset.mem_image.mp hg with ⟨p, -, rfl⟩
      exact cayleyPow_mono (one_mem_heisenbergGen n) (by omega)
        (heisenbergStaircase_mem_cayleyPow n m p)
    have hcard_le : m ^ 3 ≤ cayleyGrowth (heisenbergGen n) k := by
      calc m ^ 3 = (Finset.univ.image (heisenbergStaircase n m)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; simp [pow_three]
        _ ≤ (cayleyPow (heisenbergGen n) k).card := Finset.card_le_card hsub
    have h5 : (k : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (show k ≤ 5 * m by omega)
    have hm3 : (m : ℝ) ^ 3 ≤ (cayleyGrowth (heisenbergGen n) k : ℝ) := by exact_mod_cast hcard_le
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) h5 3]

/-- The canonical walk on $H_3(n)$ has $(1000, 3)$-moderate volume growth for all $n \ge 2$. -/
theorem heisenberg3_hasModerateGrowth (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    HasModerateGrowth (heisenbergGen n) 1000 3 := by
  refine ⟨by norm_num, fun k hk1 hkΔ ↦ ?_⟩
  set Δ := cayleyDiameter (heisenbergGen n)
  have hΔ_ge := heisenberg3_diameter_ge n; have hΔ_le := heisenberg3_diameter_le n
  have hVΔ : cayleyGrowth (heisenbergGen n) Δ = n ^ 3 := by
    rw [cayleyGrowth_cayleyDiameter (one_mem_heisenbergGen n) (heisenberg3_closure_eq_top n),
      card_heisenberg3 n]
  have hVk := heisenberg3_volume_lower n hk1 (hkΔ.trans (by omega))
  have hn3_le : (n : ℝ) ^ 3 ≤ 8 * (Δ : ℝ) ^ 3 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg n)
      (show (n : ℝ) ≤ 2 * (Δ : ℝ) by exact_mod_cast (show n ≤ 2 * Δ by omega)) 3
    linarith [show (2 * (Δ : ℝ)) ^ 3 = 8 * (Δ : ℝ) ^ 3 by ring]
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [hVΔ, Nat.cast_pow, div_pow, le_div_iff₀ (pow_pos hn_pos 3)]
  calc (1 / 1000 : ℝ) * ((k : ℝ) ^ 3 / (Δ : ℝ) ^ 3) * (n : ℝ) ^ 3
      ≤ (1 / 1000 : ℝ) * ((k : ℝ) ^ 3 / (Δ : ℝ) ^ 3) * (8 * (Δ : ℝ) ^ 3) := by gcongr
    _ = (k : ℝ) ^ 3 / 125 := by field_simp [hΔ_pos.ne']; ring
    _ ≤ (cayleyGrowth (heisenbergGen n) k : ℝ) := hVk

/-- Upper $O(n^2)$ total-variation mixing bound for the canonical walk on $H_3(n)$ ($n \ge 2$). -/
theorem heisenberg3_tvDistVec_le (n : ℕ) [NeZero n] (hn : 2 ≤ n) (k : ℕ) :
    tvDistVec (TauCeti.groupConvPow (heisenbergWalkDist n) k)
        (TauCeti.uniformProb (Heisenberg3 n)) ≤
      Real.exp 1 * dscUpperConst 1000 3 * Real.exp (-(k : ℝ) / (45 * (n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hB_ge1 : 1 ≤ dscUpperConst 1000 3 := one_le_dscUpperConst (by norm_num)
  by_cases hk : 45 * (n : ℝ) ^ 2 ≤ (k : ℝ)
  · set c : ℝ := (k : ℝ) / (45 * (n : ℝ) ^ 2) - 1
    have hc : 0 ≤ c := sub_nonneg.mpr ((one_le_div (by positivity)).mpr hk)
    have hΔ_le : (cayleyDiameter (walkSupport (heisenbergWalkDist n)) : ℝ) ≤ 3 * (n : ℝ) := by
      rw [walkSupport_heisenbergWalkDist]
      exact_mod_cast ((heisenberg3_diameter_le n).trans (Nat.sub_le (3 * n) 1))
    have hhk : (1 + c) * (cayleyDiameter (walkSupport (heisenbergWalkDist n)) : ℝ) ^ 2 / (1 / 5) ≤
        (k : ℝ) := by
      rw [show 1 + c = (k : ℝ) / (45 * (n : ℝ) ^ 2) by dsimp [c]; ring]
      have hsq :
          (cayleyDiameter (walkSupport (heisenbergWalkDist n)) : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ_le 2,
          show (3 * (n : ℝ)) ^ 2 = 9 * (n : ℝ) ^ 2 by ring]
      calc (k : ℝ) / (45 * (n : ℝ) ^ 2) *
            (cayleyDiameter (walkSupport (heisenbergWalkDist n)) : ℝ) ^ 2 / (1 / 5)
          ≤ (k : ℝ) / (45 * (n : ℝ) ^ 2) * (9 * (n : ℝ) ^ 2) / (1 / 5) := by gcongr
        _ = (k : ℝ) := by field_simp [hn_pos.ne']; ring
    have hbound := tvDistVec_groupConvPow_le_of_hasModerateGrowth
      (isProbDist_heisenbergWalkDist n) (heisenbergWalkDist_symm n)
      (by rw [walkSupport_heisenbergWalkDist]; exact one_mem_heisenbergGen n)
      (by rw [walkSupport_heisenbergWalkDist]; exact heisenberg3_closure_eq_top n)
      (by norm_num : (0 : ℝ) < 1 / 5)
      (fun s hs ↦ heisenbergWalkDist_ge_one_fifth n (walkSupport_heisenbergWalkDist n ▸ hs))
      (by norm_num : 0 < 3)
      (by rw [walkSupport_heisenbergWalkDist]; exact heisenberg3_hasModerateGrowth n hn)
      hc hhk
    refine hbound.trans_eq ?_
    rw [show -c = 1 + (-(k : ℝ) / (45 * (n : ℝ) ^ 2)) by dsimp [c]; ring, Real.exp_add]; ring
  · push Not at hk
    have htv_le1 : tvDistVec (TauCeti.groupConvPow (heisenbergWalkDist n) k)
        (TauCeti.uniformProb (Heisenberg3 n)) ≤ 1 :=
      tvDistVec_le_one (TauCeti.isProbDist_groupConvPow (isProbDist_heisenbergWalkDist n) k)
        TauCeti.isProbDist_uniformProb
    have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-(k : ℝ) / (45 * (n : ℝ) ^ 2)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h1 : 1 + -(k : ℝ) / (45 * (n : ℝ) ^ 2) = 1 - (k : ℝ) / (45 * (n : ℝ) ^ 2) := by ring
      linarith [(div_le_one (by positivity : 0 < 45 * (n : ℝ) ^ 2)).mpr hk.le]
    nlinarith [Real.exp_pos 1, Real.exp_pos (-(k : ℝ) / (45 * (n : ℝ) ^ 2))]

/-- Lower $\Omega(n^2)$ total-variation mixing bound for the canonical walk on $H_3(n)$
($n \ge 2000$). -/
theorem heisenberg3_tvDistVec_ge (n : ℕ) [NeZero n] (hn : 2000 ≤ n) (k : ℕ) :
    (1 / 2 : ℝ) * Real.exp (-8 * dscLowerRateConst 1000 3 * (k : ℝ) / (n : ℝ) ^ 2) ≤
      tvDistVec (TauCeti.groupConvPow (heisenbergWalkDist n) k)
        (TauCeti.uniformProb (Heisenberg3 n)) := by
  set Δ := cayleyDiameter (walkSupport (heisenbergWalkDist n))
  have hΔ_ge : n - 1 ≤ Δ := by
    dsimp only [Δ]; rw [walkSupport_heisenbergWalkDist]; exact heisenberg3_diameter_ge n
  have hΔ_rate : 2 * dscLowerRateConst 1000 3 ≤ (Δ : ℝ) ^ 2 := by
    rw [dscLowerRateConst_def]
    nlinarith [show (1999 : ℝ) ≤ (Δ : ℝ) by exact_mod_cast (show 1999 ≤ Δ by omega)]
  have hlb := tvDistVec_groupConvPow_ge_of_hasModerateGrowth
    (isProbDist_heisenbergWalkDist n) (heisenbergWalkDist_symm n)
    (by rw [walkSupport_heisenbergWalkDist]; exact one_mem_heisenbergGen n)
    (by rw [walkSupport_heisenbergWalkDist]; exact heisenberg3_closure_eq_top n)
    (by rw [walkSupport_heisenbergWalkDist]; exact heisenberg3_hasModerateGrowth n (by omega))
    (by omega) hΔ_rate k
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) hlb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hsq : (n : ℝ) ^ 2 ≤ 4 * (Δ : ℝ) ^ 2 := by
    nlinarith [show (n : ℝ) ≤ 2 * (Δ : ℝ) by exact_mod_cast (show n ≤ 2 * Δ by omega)]
  have hC_pos := dscLowerRateConst_pos (by norm_num : (0 : ℝ) < 1000) 3
  rw [show -8 * dscLowerRateConst 1000 3 * (k : ℝ) / (n : ℝ) ^ 2 =
      -(8 * dscLowerRateConst 1000 3 * (k : ℝ) / (n : ℝ) ^ 2) by ring,
    show -2 * dscLowerRateConst 1000 3 * (k : ℝ) / (Δ : ℝ) ^ 2 =
      -(2 * dscLowerRateConst 1000 3 * (k : ℝ) / (Δ : ℝ) ^ 2) by ring,
    neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos hΔ_pos) (sq_pos_of_pos hn_pos)]
  nlinarith [mul_nonneg hC_pos.le (Nat.cast_nonneg (α := ℝ) k)]

end HeisenbergGroup

/-! ### 2. Non-vacuity and non-commutativity witnesses -/

section Witnesses

/-- Non-vacuity and non-commutativity witness on `Heisenberg3 2`: $|H_3(2)| = 8$, the canonical
generators do not commute, and `heisenbergGen 2` has $(1000, 3)$-moderate growth. -/
theorem witness_heisenberg3_two :
    Fintype.card (Heisenberg3 2) = 8 ∧
      heisenbergX 2 * heisenbergY 2 ≠ heisenbergY 2 * heisenbergX 2 ∧
      HasModerateGrowth (heisenbergGen 2) 1000 3 := by
  refine ⟨by rw [card_heisenberg3]; norm_num, fun h ↦ ?_,
    heisenberg3_hasModerateGrowth 2 (le_refl 2)⟩
  have hb := congrArg Heisenberg3.b h; simp [heisenbergX, heisenbergY] at hb

/-- Non-vacuity witness on `Heisenberg3 3`: $|H_3(3)| = 27$, the canonical walk is ergodic,
has $(1000, 3)$-moderate growth, and satisfies $2 \le \Delta(S_3) \le 8$. -/
theorem witness_heisenberg3_three :
    Fintype.card (Heisenberg3 3) = 27 ∧
      IsErgodicWalk (heisenbergWalkDist 3) ∧
      HasModerateGrowth (heisenbergGen 3) 1000 3 ∧
      2 ≤ cayleyDiameter (heisenbergGen 3) ∧
      cayleyDiameter (heisenbergGen 3) ≤ 8 :=
  ⟨by rw [card_heisenberg3]; norm_num, isErgodicWalk_heisenbergWalkDist 3,
    heisenberg3_hasModerateGrowth 3 (by norm_num),
    heisenberg3_diameter_ge 3, heisenberg3_diameter_le 3⟩

end Witnesses

end ProbabilityTheory
