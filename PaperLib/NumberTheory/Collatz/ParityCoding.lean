module

public import PaperLib.NumberTheory.Collatz.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Data.ZMod.Basic

/-!
# Lagarias Parity Coding and Asymptotic Density for the Shortcut Collatz Map

This module formalizes Lagarias's parity-vector bijection (J. C. Lagarias, *The $3x + 1$ problem
and its generalizations*, Amer. Math. Monthly **92** (1985), 3–23, Theorem B) together with
interval counting bounds and asymptotic natural density laws built on
`ProbabilityTheory.HasAsymptoticDensity`.

Specifically, sending $n \in \mathbb{N}$ to its $(k + 1)$-bit shortcut parity vector
$j \mapsto (T^j(n) \bmod 2)$ for $0 \le j \le k$ descends to a bijection
$\mathbb{Z} / 2^{k+1}\mathbb{Z} \simeq (\mathrm{Fin}\,(k + 1) \to \mathbb{Z}/2\mathbb{Z})$.
Consequently, any prescribed set $S$ of length-$(k+1)$ parity prefixes occurs with exact count
$\lvert S \rvert$ in every period of length $2^{k+1}$, satisfies the interval bound
$\le (\lfloor (b + 1 - a) / 2^{k+1} \rfloor + 1)\lvert S \rvert$, and has asymptotic natural
density $\lvert S \rvert / 2^{k+1}$; in particular, $T^k(n)$ is odd with asymptotic natural density
$1 / 2$ for every $k \in \mathbb{N}$.

Every declaration in this module uses only standard Lean axioms (zero `sorry`, zero custom
axioms, zero `megatheorem`).

## Main declarations

- `Nat.collatzParityVec`, `Nat.collatzParityVec_def`, `Nat.collatzParityVec_apply`,
  `Nat.collatzParityVec_zero_apply`, `Nat.collatzParityVec_succ_apply`,
  `Nat.collatzParityVec_castSucc`, `Nat.collatzParityVec_last`, `Nat.collatzParityVec_periodic`:
  $(k + 1)$-bit parity vector of shortcut Collatz iterates and its recurrence and periodicity.
- `Nat.collatzStep_modEq`, `Nat.iterate_collatzStep_modEq`, `Nat.collatzParityVec_eq_of_modEq`,
  `Nat.modEq_of_collatzParityVec_eq`, `Nat.collatzParityVec_eq_iff_modEq`: congruence
  preservation and $2^{k+1}$-modulus injectivity of the parity vector.
- `Nat.collatzParityEquiv`, `Nat.collatzParityEquiv_apply`, `Nat.collatzParityEquiv_natCast`,
  `Nat.card_filter_collatzParityEquiv_mem`, `Nat.card_filter_collatzParityEquiv_last_eq_one`:
  Lagarias's bijection $\mathbb{Z}/2^{k+1}\mathbb{Z} \simeq
  (\mathrm{Fin}\,(k+1) \to \mathbb{Z}/2\mathbb{Z})$ and residue-class counting identities.
- `Nat.card_Ico_add_pow_filter_collatzParityVec_mem`,
  `Nat.card_Ico_add_mul_filter_collatzParityVec_mem`,
  `Nat.card_Icc_filter_collatzParityVec_mem_le`: exact period counts and interval upper bounds.
- `Nat.hasAsymptoticDensity_collatzParityVec_mem`,
  `Nat.hasAsymptoticDensity_odd_collatzStep_iterate`,
  `Nat.hasAsymptoticDensity_even_collatzStep_iterate`: asymptotic natural density
  $\lvert S \rvert / 2^{k+1}$ for arbitrary parity-prefix patterns and $1 / 2$ for odd/even
  $k$-th iterates.
-/

@[expose] public section

namespace Nat

open PaperLib.Nat

/-! ### 1. Shortcut Parity Vectors and $2$-adic Congruence -/

/-- The $(k + 1)$-bit Collatz parity vector $j \mapsto (T^j(n) \bmod 2) \in \mathbb{Z}/2\mathbb{Z}$
for $0 \le j \le k$. -/
def collatzParityVec (k n : ℕ) : Fin (k + 1) → ZMod 2 :=
  fun j ↦ (collatzStep^[j.1] n : ZMod 2)

/-- Definitional unfolding of `Nat.collatzParityVec`. -/
lemma collatzParityVec_def (k n : ℕ) :
    collatzParityVec k n = fun j ↦ (collatzStep^[j.1] n : ZMod 2) :=
  rfl

/-- Coordinate evaluation of `Nat.collatzParityVec`. -/
@[simp, grind =]
theorem collatzParityVec_apply (k n : ℕ) (j : Fin (k + 1)) :
    collatzParityVec k n j = (collatzStep^[j.1] n : ZMod 2) :=
  rfl

/-- Initial parity bit of `Nat.collatzParityVec`. -/
theorem collatzParityVec_zero_apply (k n : ℕ) : collatzParityVec k n 0 = (n : ZMod 2) :=
  rfl

/-- Shift identity for `Nat.collatzParityVec` along one step of `PaperLib.Nat.collatzStep`. -/
theorem collatzParityVec_succ_apply (k n : ℕ) (j : Fin (k + 1)) :
    collatzParityVec (k + 1) n j.succ = collatzParityVec k (collatzStep n) j := by
  simp only [collatzParityVec_apply, Fin.val_succ, Function.iterate_succ_apply]

/-- Prefix restriction of `Nat.collatzParityVec`. -/
theorem collatzParityVec_castSucc (k n : ℕ) (j : Fin (k + 1)) :
    collatzParityVec (k + 1) n j.castSucc = collatzParityVec k n j := by
  simp only [collatzParityVec_apply, Fin.val_castSucc]

/-- Final coordinate of `Nat.collatzParityVec`: the parity of $T^k(n)$. -/
theorem collatzParityVec_last (k n : ℕ) :
    collatzParityVec k n (Fin.last k) = (collatzStep^[k] n : ZMod 2) :=
  rfl

/-- Zero trajectory parity vector vanishes identically. -/
@[simp, grind =]
theorem collatzParityVec_zero_right (k : ℕ) : collatzParityVec k 0 = 0 := by
  ext j
  have hzero : collatzStep^[j.1] 0 = 0 := by
    induction j.1 with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, collatzStep_zero]
  simp [collatzParityVec_apply, hzero]

/-- One-step congruence preservation for `PaperLib.Nat.collatzStep`:
$m \equiv n \pmod{2^{r + 1}}$ implies $T(m) \equiv T(n) \pmod{2^r}$. -/
theorem collatzStep_modEq {m n r : ℕ} (h : m ≡ n [MOD 2 ^ (r + 1)]) :
    collatzStep m ≡ collatzStep n [MOD 2 ^ r] := by
  have h2 : m ≡ n [MOD 2] := h.of_dvd (dvd_pow_self 2 (succ_ne_zero r))
  rcases even_or_odd' m with ⟨a, rfl | rfl⟩ <;> rcases even_or_odd' n with ⟨b, rfl | rfl⟩
  · rw [collatzStep_two_mul, collatzStep_two_mul]
    rw [pow_succ'] at h
    exact h.mul_left_cancel' two_ne_zero
  · have hmod : (2 * a) % 2 = (2 * b + 1) % 2 := h2
    omega
  · have hmod : (2 * a + 1) % 2 = (2 * b) % 2 := h2
    omega
  · rw [collatzStep_two_mul_add_one, collatzStep_two_mul_add_one]
    have h2ab : 2 * a ≡ 2 * b [MOD 2 ^ (r + 1)] := h.add_right_cancel' 1
    rw [pow_succ'] at h2ab
    have hab : a ≡ b [MOD 2 ^ r] := h2ab.mul_left_cancel' two_ne_zero
    exact (hab.mul_left 3).add_right 2

/-- Iterated congruence preservation for `PaperLib.Nat.collatzStep`:
$m \equiv n \pmod{2^{j + r}}$ implies $T^j(m) \equiv T^j(n) \pmod{2^r}$. -/
theorem iterate_collatzStep_modEq {m n j r : ℕ} (h : m ≡ n [MOD 2 ^ (j + r)]) :
    collatzStep^[j] m ≡ collatzStep^[j] n [MOD 2 ^ r] := by
  induction j generalizing r with
  | zero => simpa using h
  | succ j ih =>
    rw [add_right_comm] at h
    have hj := ih (r := r + 1) h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact collatzStep_modEq hj

/-- Forward congruence invariance of `Nat.collatzParityVec`:
$m \equiv n \pmod{2^{k + 1}}$ implies identical $(k + 1)$-bit parity vectors. -/
theorem collatzParityVec_eq_of_modEq {k m n : ℕ} (h : m ≡ n [MOD 2 ^ (k + 1)]) :
    collatzParityVec k m = collatzParityVec k n := by
  ext j
  have hdvd : 2 ^ (j.1 + 1) ∣ 2 ^ (k + 1) := pow_dvd_pow 2 (by omega)
  have hiter := iterate_collatzStep_modEq (j := j.1) (r := 1) (h.of_dvd hdvd)
  rw [pow_one] at hiter
  simp only [collatzParityVec_apply]
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hiter

/-- Converse injectivity modulo $2^{k + 1}$ (Lagarias 1985):
equal $(k + 1)$-bit parity vectors force $m \equiv n \pmod{2^{k + 1}}$. -/
theorem modEq_of_collatzParityVec_eq :
    ∀ {k m n : ℕ}, collatzParityVec k m = collatzParityVec k n → m ≡ n [MOD 2 ^ (k + 1)]
  | 0, m, n, h => by
    have h0 := congrFun h 0
    simp only [collatzParityVec_apply, Fin.val_zero, Function.iterate_zero_apply] at h0
    simpa [pow_one] using (ZMod.natCast_eq_natCast_iff m n 2).mp h0
  | k + 1, m, n, h => by
    have h0 := congrFun h 0
    simp only [collatzParityVec_apply, Fin.val_zero, Function.iterate_zero_apply] at h0
    have hmod2 : m ≡ n [MOD 2] := (ZMod.natCast_eq_natCast_iff m n 2).mp h0
    have htail : collatzParityVec k (collatzStep m) = collatzParityVec k (collatzStep n) := by
      ext j
      simpa [collatzParityVec_succ_apply] using congrFun h j.succ
    have hstep : collatzStep m ≡ collatzStep n [MOD 2 ^ (k + 1)] :=
      modEq_of_collatzParityVec_eq htail
    rcases even_or_odd' m with ⟨a, rfl | rfl⟩ <;> rcases even_or_odd' n with ⟨b, rfl | rfl⟩
    · rw [collatzStep_two_mul, collatzStep_two_mul] at hstep
      rw [pow_succ']
      exact hstep.mul_left' 2
    · have hmod : (2 * a) % 2 = (2 * b + 1) % 2 := hmod2
      omega
    · have hmod : (2 * a + 1) % 2 = (2 * b) % 2 := hmod2
      omega
    · rw [collatzStep_two_mul_add_one, collatzStep_two_mul_add_one] at hstep
      have h3 : 3 * a ≡ 3 * b [MOD 2 ^ (k + 1)] := hstep.add_right_cancel' 2
      have hcop : gcd (2 ^ (k + 1)) 3 = 1 :=
        ((by decide : Coprime 2 3).pow_left (k + 1)).gcd_eq_one
      have hab : a ≡ b [MOD 2 ^ (k + 1)] := by
        simpa [hcop] using h3.cancel_left_div_gcd (pow_pos (by omega : 0 < 2) (k + 1))
      rw [pow_succ']
      exact (hab.mul_left' 2).add_right 1

/-- Complete characterization of parity-vector equality modulo $2^{k + 1}$. -/
theorem collatzParityVec_eq_iff_modEq {k m n : ℕ} :
    collatzParityVec k m = collatzParityVec k n ↔ m ≡ n [MOD 2 ^ (k + 1)] :=
  ⟨modEq_of_collatzParityVec_eq, collatzParityVec_eq_of_modEq⟩

/-- Periodicity of `Nat.collatzParityVec` with period $2^{k + 1}$. -/
theorem collatzParityVec_periodic (k n : ℕ) :
    collatzParityVec k (n + 2 ^ (k + 1)) = collatzParityVec k n :=
  collatzParityVec_eq_of_modEq (by simp)

/-! ### 2. Lagarias's Parity Bijection and Residue Counting -/

/-- **Lagarias (1985) Theorem B**: the canonical bijection
$\mathbb{Z} / 2^{k+1}\mathbb{Z} \simeq (\mathrm{Fin}\,(k + 1) \to \mathbb{Z}/2\mathbb{Z})$
mapping $x \bmod 2^{k+1}$ to the $(k + 1)$-bit shortcut Collatz parity vector of `x.val`. -/
noncomputable def collatzParityEquiv (k : ℕ) :
    ZMod (2 ^ (k + 1)) ≃ (Fin (k + 1) → ZMod 2) :=
  Equiv.ofBijective (fun x ↦ collatzParityVec k x.val) (by
    have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ ?_, ?_⟩
    · have hmod := modEq_of_collatzParityVec_eq hxy
      exact ZMod.val_injective _ (hmod.eq_of_lt_of_lt (ZMod.val_lt x) (ZMod.val_lt y))
    · rw [ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin])

/-- Unfolding formula for `Nat.collatzParityEquiv`. -/
theorem collatzParityEquiv_apply (k : ℕ) (x : ZMod (2 ^ (k + 1))) :
    collatzParityEquiv k x = collatzParityVec k x.val :=
  rfl

/-- Evaluation of `Nat.collatzParityEquiv` on natural-number residue casts. -/
@[simp, grind =]
theorem collatzParityEquiv_natCast (k n : ℕ) :
    collatzParityEquiv k (n : ZMod (2 ^ (k + 1))) = collatzParityVec k n := by
  rw [collatzParityEquiv_apply, ZMod.val_natCast]
  exact collatzParityVec_eq_of_modEq (mod_modEq n (2 ^ (k + 1)))

/-- Exact residue count of any parity-vector subset `S` modulo $2^{k + 1}$. -/
theorem card_filter_collatzParityEquiv_mem (k : ℕ) (S : Finset (Fin (k + 1) → ZMod 2)) :
    (Finset.univ.filter (fun x : ZMod (2 ^ (k + 1)) ↦ collatzParityEquiv k x ∈ S)).card =
      S.card := by
  have heq :
      Finset.univ.filter (fun x : ZMod (2 ^ (k + 1)) ↦ collatzParityEquiv k x ∈ S) =
        S.map (collatzParityEquiv k).symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      exact ⟨collatzParityEquiv k x, hx, (collatzParityEquiv k).symm_apply_apply x⟩
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
  rw [heq, Finset.card_map]

private theorem card_filter_parityVec_last_eq_one (k : ℕ) :
    (Finset.univ.filter (fun v : Fin (k + 1) → ZMod 2 ↦ v (Fin.last k) = 1)).card = 2 ^ k := by
  let S := Finset.univ.filter (fun v : Fin (k + 1) → ZMod 2 ↦ v (Fin.last k) = 1)
  have hbij : (Finset.univ : Finset (Fin k → ZMod 2)).card = S.card := by
    refine Finset.card_bij (fun w _ ↦ Fin.snoc w (1 : ZMod 2)) ?_ ?_ ?_
    · intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.snoc_last _ _⟩
    · intro w₁ _ w₂ _ hw
      ext i
      have hi := congrFun hw i.castSucc
      simpa [Fin.snoc_castSucc] using hi
    · intro v hv
      refine ⟨fun i : Fin k ↦ v i.castSucc, Finset.mem_univ _, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact (Finset.mem_filter.mp hv).2.symm
      · rw [Fin.snoc_castSucc]
  rw [← hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exactly half ($2^k$ of $2^{k + 1}$) of all residues modulo $2^{k + 1}$ produce an odd $k$-th
shortcut Collatz iterate. -/
theorem card_filter_collatzParityEquiv_last_eq_one (k : ℕ) :
    (Finset.univ.filter
      (fun x : ZMod (2 ^ (k + 1)) ↦ collatzParityEquiv k x (Fin.last k) = 1)).card = 2 ^ k := by
  let S := Finset.univ.filter (fun v : Fin (k + 1) → ZMod 2 ↦ v (Fin.last k) = 1)
  have hfilter :
      Finset.univ.filter
          (fun x : ZMod (2 ^ (k + 1)) ↦ collatzParityEquiv k x (Fin.last k) = 1) =
        Finset.univ.filter (fun x : ZMod (2 ^ (k + 1)) ↦ collatzParityEquiv k x ∈ S) := by
    ext x
    simp [S]
  rw [hfilter, card_filter_collatzParityEquiv_mem, card_filter_parityVec_last_eq_one]

/-! ### 3. Interval Counting Bounds and Asymptotic Natural Density -/

/-- Exact pattern count over any single period `[a, a + 2 ^ (k + 1))`:
every parity-vector set `S` occurs exactly `S.card` times. -/
theorem card_Ico_add_pow_filter_collatzParityVec_mem (k a : ℕ)
    (S : Finset (Fin (k + 1) → ZMod 2)) :
    ((Finset.Ico a (a + 2 ^ (k + 1))).filter (fun n ↦ collatzParityVec k n ∈ S)).card =
      S.card := by
  have hM : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have htarget := card_filter_collatzParityEquiv_mem k S
  rw [← htarget]
  refine Finset.card_bij (fun n _ ↦ (n : ZMod (2 ^ (k + 1)))) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨Finset.mem_univ _, by simpa [collatzParityEquiv_natCast] using hn.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have hmod : n₁ ≡ n₂ [MOD 2 ^ (k + 1)] :=
      (ZMod.natCast_eq_natCast_iff n₁ n₂ (2 ^ (k + 1))).mp heq
    have h1a : a ≤ n₁ := hn₁.1.1
    have h1b : n₁ < a + 2 ^ (k + 1) := hn₁.1.2
    have h2a : a ≤ n₂ := hn₂.1.1
    have h2b : n₂ < a + 2 ^ (k + 1) := hn₂.1.2
    have habs : |(n₂ : ℤ) - (n₁ : ℤ)| < (2 ^ (k + 1) : ℕ) := by
      rw [abs_sub_lt_iff]
      constructor <;> omega
    exact hmod.eq_of_abs_lt habs
  · intro x hx
    rw [Finset.mem_filter] at hx
    let r : ℕ := (x - (a : ZMod (2 ^ (k + 1)))).val
    have hr : r < 2 ^ (k + 1) := ZMod.val_lt _
    refine ⟨a + r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · have hcast : ((a + r : ℕ) : ZMod (2 ^ (k + 1))) = x := by
        simp only [Nat.cast_add, r, ZMod.natCast_zmod_val, add_sub_cancel]
      rw [← collatzParityEquiv_natCast, hcast]
      exact hx.2
    · simp only [Nat.cast_add, r, ZMod.natCast_zmod_val, add_sub_cancel]

/-- Exact pattern count over $q$ consecutive periods `[a, a + q * 2 ^ (k + 1))`. -/
theorem card_Ico_add_mul_filter_collatzParityVec_mem (k a q : ℕ)
    (S : Finset (Fin (k + 1) → ZMod 2)) :
    ((Finset.Ico a (a + q * 2 ^ (k + 1))).filter (fun n ↦ collatzParityVec k n ∈ S)).card =
      q * S.card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico a (a + (q + 1) * 2 ^ (k + 1)) =
        Finset.Ico a (a + q * 2 ^ (k + 1)) ∪
          Finset.Ico (a + q * 2 ^ (k + 1)) (a + q * 2 ^ (k + 1) + 2 ^ (k + 1)) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_union]
      have hmul : a + (q + 1) * 2 ^ (k + 1) = a + q * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      rw [hmul]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hmid : n < a + q * 2 ^ (k + 1)
        · exact Or.inl ⟨h1, hmid⟩
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, Nat.lt_add_right (2 ^ (k + 1)) h2⟩
        · exact ⟨le_trans (Nat.le_add_right a _) h1, h2⟩
    have hdisj : Disjoint
        ((Finset.Ico a (a + q * 2 ^ (k + 1))).filter (fun n ↦ collatzParityVec k n ∈ S))
        ((Finset.Ico (a + q * 2 ^ (k + 1)) (a + q * 2 ^ (k + 1) + 2 ^ (k + 1))).filter
          (fun n ↦ collatzParityVec k n ∈ S)) := by
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rw [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
      card_Ico_add_pow_filter_collatzParityVec_mem]
    ring

/-- Interval counting bound: in any closed interval `[a, b]`, the number of integers whose
$(k + 1)$-bit shortcut parity vector lies in `S` is at most
`((b + 1 - a) / 2 ^ (k + 1) + 1) * S.card`. -/
theorem card_Icc_filter_collatzParityVec_mem_le (k a b : ℕ)
    (S : Finset (Fin (k + 1) → ZMod 2)) :
    ((Finset.Icc a b).filter (fun n ↦ collatzParityVec k n ∈ S)).card ≤
      ((b + 1 - a) / 2 ^ (k + 1) + 1) * S.card := by
  let M := 2 ^ (k + 1)
  let q := (b + 1 - a) / M + 1
  have hM : 0 < M := pow_pos (by omega : 0 < 2) (k + 1)
  have hdm : b + 1 - a < q * M := by
    have h1 := Nat.div_add_mod (b + 1 - a) M
    have h2 := Nat.mod_lt (b + 1 - a) hM
    dsimp only [q]
    nlinarith
  have hsub : (Finset.Icc a b).filter (fun n ↦ collatzParityVec k n ∈ S) ⊆
      (Finset.Ico a (a + q * M)).filter (fun n ↦ collatzParityVec k n ∈ S) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  exact (Finset.card_le_card hsub).trans_eq (card_Ico_add_mul_filter_collatzParityVec_mem k a q S)

/-- Asymptotic natural density of integers whose $(k + 1)$-bit shortcut Collatz parity vector lies
in `S` equals `S.card / 2 ^ (k + 1)`. -/
theorem hasAsymptoticDensity_collatzParityVec_mem (k : ℕ)
    (S : Finset (Fin (k + 1) → ZMod 2)) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | collatzParityVec k n ∈ S}
      ((S.card : ℝ) / 2 ^ (k + 1)) := by
  let M := 2 ^ (k + 1)
  have hM : M ≠ 0 := pow_ne_zero _ two_ne_zero
  have hM' : NeZero M := ⟨hM⟩
  let B : (Fin (k + 1) → ZMod 2) → Set ℕ :=
    fun v ↦ {n : ℕ | n % M = ((collatzParityEquiv k).symm v).val % M}
  have hunion : {n : ℕ | collatzParityVec k n ∈ S} = ⋃ v ∈ S, B v := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, B]
    constructor
    · intro hn
      refine ⟨collatzParityVec k n, hn, ?_⟩
      have heq : (n : ZMod M) = (collatzParityEquiv k).symm (collatzParityVec k n) := by
        rw [← collatzParityEquiv_natCast k n, Equiv.symm_apply_apply]
      rw [← ZMod.natCast_zmod_val ((collatzParityEquiv k).symm (collatzParityVec k n)),
        ZMod.natCast_eq_natCast_iff'] at heq
      exact heq
    · rintro ⟨v, hv, hn⟩
      have heq : (n : ZMod M) = (collatzParityEquiv k).symm v := by
        rw [← ZMod.natCast_zmod_val ((collatzParityEquiv k).symm v),
          ZMod.natCast_eq_natCast_iff']
        exact hn
      have hvec : collatzParityVec k n = v := by
        rw [← collatzParityEquiv_natCast k n, heq, Equiv.apply_symm_apply]
      exact hvec ▸ hv
  have hdisj : (S : Set (Fin (k + 1) → ZMod 2)).PairwiseDisjoint B := by
    intro v₁ _ v₂ _ hne
    refine Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ ?_
    simp only [Set.mem_ofPred_eq, B] at hn₁ hn₂
    have hmod : ((collatzParityEquiv k).symm v₁).val % M =
        ((collatzParityEquiv k).symm v₂).val % M :=
      hn₁.symm.trans hn₂
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact hne ((collatzParityEquiv k).symm.injective (ZMod.val_injective M hmod))
  have hpiece : ∀ v ∈ S, ProbabilityTheory.HasAsymptoticDensity (B v) (1 / (M : ℝ)) :=
    fun v _ ↦ ProbabilityTheory.hasAsymptoticDensity_mod hM ((collatzParityEquiv k).symm v).val
  have hsum : (∑ _v ∈ S, (1 / (M : ℝ))) = (S.card : ℝ) / 2 ^ (k + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    push_cast [M]
    rfl
  rw [hunion, ← hsum]
  exact ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint S hdisj hpiece

private lemma odd_iff_zmod_two_eq_one (m : ℕ) : Odd m ↔ (m : ZMod 2) = 1 := by
  rcases even_or_odd' m with ⟨a, rfl | rfl⟩
  · constructor
    · intro hodd
      exfalso
      exact (not_even_iff_odd.mpr hodd) (even_two_mul a)
    · intro h1
      exfalso
      have h0 : ((2 * a : ℕ) : ZMod 2) = 0 := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        rw [show (2 : ZMod 2) = 0 from by decide, zero_mul]
      rw [h0] at h1
      exact zero_ne_one h1
  · constructor
    · intro _
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [show (2 : ZMod 2) = 0 from by decide, zero_mul, zero_add]
    · intro _
      exact ⟨a, rfl⟩

/-- For every $k \in \mathbb{N}$, the set of natural numbers whose $k$-th shortcut Collatz iterate
$T^k(n)$ is odd has asymptotic natural density $1 / 2$. -/
theorem hasAsymptoticDensity_odd_collatzStep_iterate (k : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Odd (collatzStep^[k] n)} (1 / 2) := by
  let S : Finset (Fin (k + 1) → ZMod 2) :=
    Finset.univ.filter (fun v ↦ v (Fin.last k) = 1)
  have hset : {n : ℕ | Odd (collatzStep^[k] n)} = {n : ℕ | collatzParityVec k n ∈ S} := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, S,
      collatzParityVec_last]
    exact odd_iff_zmod_two_eq_one (collatzStep^[k] n)
  have hdens : (S.card : ℝ) / 2 ^ (k + 1) = 1 / 2 := by
    rw [card_filter_parityVec_last_eq_one]
    push_cast
    rw [pow_succ]
    have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [hpow]
  rw [hset, ← hdens]
  exact hasAsymptoticDensity_collatzParityVec_mem k S

/-- For every $k \in \mathbb{N}$, the set of natural numbers whose $k$-th shortcut Collatz iterate
$T^k(n)$ is even has asymptotic natural density $1 / 2$. -/
theorem hasAsymptoticDensity_even_collatzStep_iterate (k : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Even (collatzStep^[k] n)} (1 / 2) := by
  have hcompl : {n : ℕ | Even (collatzStep^[k] n)} = {n : ℕ | Odd (collatzStep^[k] n)}ᶜ := by
    ext n
    simp [not_odd_iff_even]
  rw [hcompl, show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
  exact (hasAsymptoticDensity_odd_collatzStep_iterate k).compl

/-- Concrete bijection witness at $k = 1$: the residues $0, 1, 2, 3 \in \mathbb{Z}/4\mathbb{Z}$
exhaust all four $2$-bit parity vectors $(0,0), (1,0), (0,1), (1,1)$ under
`collatzParityEquiv 1`. -/
theorem collatzParityEquiv_one_witnesses :
    collatzParityEquiv 1 (0 : ZMod 4) = ![0, 0] ∧
      collatzParityEquiv 1 (1 : ZMod 4) = ![1, 0] ∧
      collatzParityEquiv 1 (2 : ZMod 4) = ![0, 1] ∧
      collatzParityEquiv 1 (3 : ZMod 4) = ![1, 1] := by
  have hs3 : collatzStep 3 = 5 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, collatzStep_two_mul_add_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (0 : ZMod 4) = ((0 : ℕ) : ZMod 4) by rfl, collatzParityEquiv_natCast]
    ext j
    fin_cases j <;> simp
  · rw [show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) by rfl, collatzParityEquiv_natCast]
    ext j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.val_zero, Fin.val_one,
        collatzParityVec_apply, Function.iterate_zero_apply, Function.iterate_one,
        collatzStep_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      decide
  · rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by rfl, collatzParityEquiv_natCast]
    ext j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.val_zero, Fin.val_one,
        collatzParityVec_apply, Function.iterate_zero_apply, Function.iterate_one,
        collatzStep_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      decide
  · rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by rfl, collatzParityEquiv_natCast]
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, collatzParityVec_apply,
        Function.iterate_zero_apply, Matrix.cons_val_zero]
      decide
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, collatzParityVec_apply,
        Function.iterate_one, hs3, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      decide

end Nat
