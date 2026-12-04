/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Laurent
public import PaperLib.Algebra.QuantumGroup.Yangian.Representation

/-!
# Spectral Shift Automorphisms of Yangians

This file constructs the spectral shift algebra automorphism
$\tau_a : Y(\mathfrak{g}) \xrightarrow{\sim} Y(\mathfrak{g})$ ($a \in \mathbb{C}$) in Drinfeld's
second presentation, sending each mode $Z_{i, r}$ ($Z \in \{X^+, X^-, H\}$) to
$\sum_{k = 0}^r \binom{r}{k} a^{r - k} Z_{i, k}$, and develops its interaction with formal Laurent
weight generating series, Drinfeld polynomials, and highest-weight representations.

## Main declarations

* `Yangian.spectralShiftHom`, `Yangian.spectralShift`: the spectral shift $\mathbb{C}$-algebra
  endomorphism and automorphism of `Yangian A d`, satisfying `spectralShiftHom A d 0 = id` and
  `(spectralShiftHom A d a).comp (spectralShiftHom A d b) = spectralShiftHom A d (a + b)`.
* `Yangian.evalMatSl2_comp_spectralShiftHom`: compatibility of `spectralShiftHom` on
  `YangianSl2` with the $2 \times 2$ matrix evaluation homomorphisms `evalMatSl2`.
* `Yangian.shiftWeight`, `Yangian.laurentShift_neg_weightSeries`,
  `Yangian.hasDrinfeldPoly_shiftWeight`: binomial shift action on highest-weight sequences,
  compatibility with `laurentShift (-a)` on `weightSeries`, and shift of Drinfeld polynomials
  $P(u) \mapsto P(u - a)$.
* `Yangian.SpectralShiftModule`, `Yangian.spectralShiftLinearEquiv`,
  `Yangian.isSimpleModule_spectralShiftModule_iff`,
  `Yangian.isPrimitiveVector_spectralShiftModule`,
  `Yangian.isHighestWeightVector_spectralShiftModule`,
  `Yangian.isHighestWeightModule_spectralShiftModule`: pullback module structure along
  `spectralShift A d a`, preserving finite dimensionality, simplicity, and highest-weight
  structure with shifted weights `fun i ↦ shiftWeight a (μ i)`.
-/

public section

namespace Yangian

/-! ### Binomial Mode-Shift Operator and Defining Relations -/

section BinomialShiftHelpers

private noncomputable def shiftSeq {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (a : ℂ) (f : ℕ → M) (r : ℕ) : M :=
  ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • f k

private lemma shiftSeq_zero_right {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (a : ℂ) (f : ℕ → M) : shiftSeq a f 0 = f 0 := by
  simp [shiftSeq]

private lemma shiftSeq_zero_left {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : ℕ → M) (r : ℕ) : shiftSeq 0 f r = f r := by
  rw [shiftSeq, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [zero_pow (by omega), mul_zero, zero_smul]]
  simp

private lemma shiftSeq_add_fn {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (a : ℂ) (f g : ℕ → M) (r : ℕ) :
    shiftSeq a (fun k ↦ f k + g k) r = shiftSeq a f r + shiftSeq a g r := by
  simp only [shiftSeq, smul_add, Finset.sum_add_distrib]

private lemma shiftSeq_smul_fn {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (a c : ℂ) (f : ℕ → M) (r : ℕ) :
    shiftSeq a (fun k ↦ c • f k) r = c • shiftSeq a f r := by
  simp only [shiftSeq, Finset.smul_sum, smul_comm _ c]

private lemma algHom_shiftSeq {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    (φ : B →ₐ[ℂ] C) (a : ℂ) (f : ℕ → B) (r : ℕ) :
    φ (shiftSeq a f r) = shiftSeq a (fun k ↦ φ (f k)) r := by
  simp only [shiftSeq, map_sum, map_smul]

private lemma shiftSeq_succ {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (a : ℂ) (f : ℕ → M) (r : ℕ) :
    shiftSeq a f (r + 1) = a • shiftSeq a f r + shiftSeq a (fun k ↦ f (k + 1)) r := by
  rw [shiftSeq, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
    Nat.choose_succ_succ, Nat.cast_add, add_mul, add_smul, Finset.sum_add_distrib]
  have ha : a • shiftSeq a f r =
      (∑ k ∈ Finset.range (r + 1), ((r.choose (k + 1) : ℂ) * a ^ (r - k)) • f (k + 1)) +
        a ^ (r + 1) • f 0 := by
    cases r with
    | zero => simp [shiftSeq]
    | succ m =>
      rw [shiftSeq, Finset.smul_sum, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, smul_smul]
      rw [Finset.sum_range_succ (f := fun k ↦
        (((m + 1).choose (k + 1) : ℂ) * a ^ (m + 1 - k)) • f (k + 1))]
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        congr 1
        rw [show m + 1 - (k + 1) = m - k by omega, show m + 1 - k = (m - k) + 1 by omega, pow_succ]
        ring
      · congr 1; ring
  rw [show shiftSeq a (fun k ↦ f (k + 1)) r =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • f (k + 1) from rfl, ha]
  abel

private lemma shiftSeq_shiftSeq {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (a b : ℂ) (f : ℕ → M) (r : ℕ) :
    shiftSeq a (shiftSeq b f) r = shiftSeq (a + b) f r := by
  induction r generalizing f with
  | zero => simp [shiftSeq_zero_right]
  | succ r ih =>
    rw [shiftSeq_succ, ih f]
    have hstep : (fun k ↦ shiftSeq b f (k + 1)) =
        fun k ↦ b • shiftSeq b f k + shiftSeq b (fun j ↦ f (j + 1)) k :=
      funext fun k ↦ shiftSeq_succ b f k
    rw [hstep, shiftSeq_add_fn, shiftSeq_smul_fn, ih f, ih (fun j ↦ f (j + 1)),
      ← add_assoc, ← add_smul, ← shiftSeq_succ]

private lemma shiftSeq_add_index {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (a : ℂ) (h : ℕ → M) (r s : ℕ) :
    shiftSeq a (fun k ↦ shiftSeq a (fun l ↦ h (k + l)) s) r = shiftSeq a h (r + s) := by
  induction s generalizing h with
  | zero => simp [shiftSeq_zero_right]
  | succ s ih =>
    have hstep : (fun k ↦ shiftSeq a (fun l ↦ h (k + l)) (s + 1)) =
        fun k ↦ a • shiftSeq a (fun l ↦ h (k + l)) s +
          shiftSeq a (fun l ↦ h ((k + l) + 1)) s :=
      funext fun k ↦ shiftSeq_succ a (fun l ↦ h (k + l)) s
    rw [hstep, shiftSeq_add_fn, shiftSeq_smul_fn, ih h, ih (fun m ↦ h (m + 1)),
      ← Nat.add_assoc, ← shiftSeq_succ]

private lemma shiftSeq_mul_shiftSeq {B : Type*} [Ring B] [Algebra ℂ B]
    (a : ℂ) (u v : ℕ → B) (r s : ℕ) :
    shiftSeq a u r * shiftSeq a v s =
      ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (s + 1),
        (((r.choose k : ℂ) * a ^ (r - k)) * ((s.choose l : ℂ) * a ^ (s - l))) • (u k * v l) := by
  rw [shiftSeq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [shiftSeq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ smul_mul_smul_comm _ _ _ _

private lemma shiftSeq_mul_shiftSeq_rev {B : Type*} [Ring B] [Algebra ℂ B]
    (a : ℂ) (u v : ℕ → B) (r s : ℕ) :
    shiftSeq a v s * shiftSeq a u r =
      ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (s + 1),
        (((r.choose k : ℂ) * a ^ (r - k)) * ((s.choose l : ℂ) * a ^ (s - l))) • (v l * u k) := by
  rw [shiftSeq_mul_shiftSeq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; ring

private lemma shiftSeq_mul_comm {B : Type*} [Ring B] [Algebra ℂ B]
    (a : ℂ) {f g : ℕ → B} (hcomm : ∀ k l, f k * g l = g l * f k) (r s : ℕ) :
    shiftSeq a f r * shiftSeq a g s = shiftSeq a g s * shiftSeq a f r := by
  rw [shiftSeq_mul_shiftSeq, shiftSeq_mul_shiftSeq_rev]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hcomm]

private lemma zero_comm_shiftSeq {B : Type*} [Ring B] [Algebra ℂ B]
    (a γ : ℂ) {h₀ : B} {f : ℕ → B}
    (hrel : ∀ k, h₀ * f k - f k * h₀ = γ • f k) (s : ℕ) :
    h₀ * shiftSeq a f s - shiftSeq a f s * h₀ = γ • shiftSeq a f s := by
  simp only [shiftSeq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hrel, smul_comm]

private lemma shiftSeq_succ_comm_rel {B : Type*} [Ring B] [Algebra ℂ B]
    (a γ : ℂ) {f g : ℕ → B}
    (hrel : ∀ k l,
      (f (k + 1) * g l - g l * f (k + 1)) - (f k * g (l + 1) - g (l + 1) * f k) =
        γ • (f k * g l + g l * f k))
    (r s : ℕ) :
    (shiftSeq a f (r + 1) * shiftSeq a g s - shiftSeq a g s * shiftSeq a f (r + 1)) -
      (shiftSeq a f r * shiftSeq a g (s + 1) - shiftSeq a g (s + 1) * shiftSeq a f r) =
      γ • (shiftSeq a f r * shiftSeq a g s + shiftSeq a g s * shiftSeq a f r) := by
  have hcancel :
      (shiftSeq a f (r + 1) * shiftSeq a g s - shiftSeq a g s * shiftSeq a f (r + 1)) -
        (shiftSeq a f r * shiftSeq a g (s + 1) - shiftSeq a g (s + 1) * shiftSeq a f r) =
      (shiftSeq a (fun k ↦ f (k + 1)) r * shiftSeq a g s -
          shiftSeq a g s * shiftSeq a (fun k ↦ f (k + 1)) r) -
        (shiftSeq a f r * shiftSeq a (fun l ↦ g (l + 1)) s -
          shiftSeq a (fun l ↦ g (l + 1)) s * shiftSeq a f r) := by
    rw [shiftSeq_succ a f r, shiftSeq_succ a g s]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    abel
  rw [hcancel, shiftSeq_mul_shiftSeq, shiftSeq_mul_shiftSeq_rev, shiftSeq_mul_shiftSeq,
    shiftSeq_mul_shiftSeq_rev, shiftSeq_mul_shiftSeq, shiftSeq_mul_shiftSeq_rev]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← smul_sub, ← smul_sub, ← smul_sub, hrel k l, ← smul_add, smul_comm]

private lemma shiftSeq_comm_same {B : Type*} [Ring B] [Algebra ℂ B]
    (a : ℂ) {f g h : ℕ → B}
    (hrel : ∀ k l, f k * g l - g l * f k = h (k + l)) (r s : ℕ) :
    shiftSeq a f r * shiftSeq a g s - shiftSeq a g s * shiftSeq a f r =
      shiftSeq a h (r + s) := by
  calc shiftSeq a f r * shiftSeq a g s - shiftSeq a g s * shiftSeq a f r
      = ∑ k ∈ Finset.range (r + 1),
          ((r.choose k : ℂ) * a ^ (r - k)) •
            ∑ l ∈ Finset.range (s + 1),
              ((s.choose l : ℂ) * a ^ (s - l)) • (f k * g l - g l * f k) := by
        rw [shiftSeq_mul_shiftSeq, shiftSeq_mul_shiftSeq_rev, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul, smul_sub]
    _ = shiftSeq a (fun k ↦ shiftSeq a (fun l ↦ h (k + l)) s) r := by
        simp only [hrel, shiftSeq]
    _ = shiftSeq a h (r + s) := shiftSeq_add_index a h r s

private lemma nestedComm_zero_right {B : Type*} [Ring B] (xs : List B) :
    nestedComm xs (0 : B) = 0 := by
  induction xs with
  | nil => exact nestedComm_nil 0
  | cons x xs ih => rw [nestedComm_cons, ih, mul_zero, zero_mul, sub_zero]

private lemma nestedComm_add_right {B : Type*} [Ring B] (xs : List B) (y₁ y₂ : B) :
    nestedComm xs (y₁ + y₂) = nestedComm xs y₁ + nestedComm xs y₂ := by
  induction xs with
  | nil => simp only [nestedComm_nil]
  | cons x xs ih =>
    rw [nestedComm_cons, ih, mul_add, add_mul, nestedComm_cons, nestedComm_cons]; abel

private lemma nestedComm_smul_right {B : Type*} [Ring B] [Algebra ℂ B]
    (xs : List B) (c : ℂ) (y : B) :
    nestedComm xs (c • y) = c • nestedComm xs y := by
  induction xs with
  | nil => simp only [nestedComm_nil]
  | cons x xs ih =>
    rw [nestedComm_cons, ih, mul_smul_comm, smul_mul_assoc, ← smul_sub, nestedComm_cons]

private lemma nestedComm_sum_right {B α : Type*} [Ring B] (xs : List B)
    (S : Finset α) (f : α → B) :
    nestedComm xs (∑ i ∈ S, f i) = ∑ i ∈ S, nestedComm xs (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nestedComm_zero_right]
  | insert a S ha ih => rw [Finset.sum_insert ha, nestedComm_add_right, ih, Finset.sum_insert ha]

private lemma nestedComm_sum_cons {B α : Type*} [Ring B] (S : Finset α) (f : α → B)
    (xs : List B) (y : B) :
    nestedComm ((∑ i ∈ S, f i) :: xs) y = ∑ i ∈ S, nestedComm (f i :: xs) y := by
  rw [nestedComm_cons, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (nestedComm_cons (f i) xs y).symm

private lemma nestedComm_smul_cons {B : Type*} [Ring B] [Algebra ℂ B]
    (c : ℂ) (x : B) (xs : List B) (y : B) :
    nestedComm ((c • x) :: xs) y = c • nestedComm (x :: xs) y := by
  rw [nestedComm_cons, smul_mul_assoc, mul_smul_comm, ← smul_sub, nestedComm_cons]

private lemma nestedComm_ofFn_sum {B : Type*} [Ring B] [Algebra ℂ B] :
    ∀ (m : ℕ) (S : Fin m → Finset ℕ) (c : Fin m → ℕ → ℂ) (g : ℕ → B) (y : B),
      nestedComm (List.ofFn fun t : Fin m ↦ ∑ k ∈ S t, c t k • g k) y =
        ∑ k ∈ Fintype.piFinset S,
          (∏ t : Fin m, c t (k t)) • nestedComm (List.ofFn fun t ↦ g (k t)) y
  | 0, S, c, g, y => by
    have huniq : Fintype.piFinset S = {Fin.elim0} := by
      ext k
      rw [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim k Fin.elim0, fun _ t ↦ t.elim0⟩
    rw [huniq, Finset.sum_singleton]; simp
  | m + 1, S, c, g, y => by
    rw [List.ofFn_succ, nestedComm_sum_cons]
    have hcons : ∀ k₀ ∈ S 0,
        nestedComm
            ((c 0 k₀ • g k₀) :: List.ofFn fun t : Fin m ↦ ∑ k ∈ S t.succ, c t.succ k • g k) y =
          ∑ k' ∈ Fintype.piFinset (fun t : Fin m ↦ S t.succ),
            (c 0 k₀ * ∏ t : Fin m, c t.succ (k' t)) •
              nestedComm (g k₀ :: List.ofFn fun t ↦ g (k' t)) y := fun k₀ _ ↦ by
      rw [nestedComm_smul_cons, nestedComm_cons,
        nestedComm_ofFn_sum m (fun t ↦ S t.succ) (fun t ↦ c t.succ) g y,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, ← nestedComm_cons]
    rw [Finset.sum_congr rfl hcons, ← Finset.sum_product']
    refine Finset.sum_nbij (fun p : ℕ × (Fin m → ℕ) ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨k₀, k'⟩ hp
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      exact Fintype.mem_piFinset.mpr (Fin.forall_fin_succ.mpr ⟨hp.1, hp.2⟩)
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      have ha : a₁ = a₂ := by simpa using congrFun heq 0
      have hb : b₁ = b₂ := funext fun t ↦ by simpa using congrFun heq t.succ
      exact Prod.ext ha hb
    · intro k hk
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hk
      exact ⟨(k 0, Fin.tail k), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨hk 0, Fintype.mem_piFinset.mpr fun t ↦ hk t.succ⟩), Fin.cons_self_tail k⟩
    · rintro ⟨k₀, k'⟩ _
      rw [Fin.prod_univ_succ, List.ofFn_succ]
      simp

private lemma shiftSeq_serre {B : Type*} [Ring B] [Algebra ℂ B]
    (a : ℂ) {m : ℕ} {f g : ℕ → B}
    (hserre : ∀ (k : Fin m → ℕ) (l : ℕ),
      ∑ π : Equiv.Perm (Fin m), nestedComm (List.ofFn fun t ↦ f (k (π t))) (g l) = 0)
    (r : Fin m → ℕ) (s : ℕ) :
    ∑ π : Equiv.Perm (Fin m),
      nestedComm (List.ofFn fun t ↦ shiftSeq a f (r (π t))) (shiftSeq a g s) = 0 := by
  rw [show shiftSeq a g s =
      ∑ l ∈ Finset.range (s + 1), ((s.choose l : ℂ) * a ^ (s - l)) • g l from rfl]
  simp only [nestedComm_sum_right, nestedComm_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← Finset.smul_sum]
  suffices h0 : ∑ π : Equiv.Perm (Fin m),
      nestedComm (List.ofFn fun t ↦ shiftSeq a f (r (π t))) (g l) = 0 by
    rw [h0, smul_zero]
  let U : Finset (Fin m → ℕ) := Fintype.piFinset fun u ↦ Finset.range (r u + 1)
  have hexp : ∀ π : Equiv.Perm (Fin m),
      nestedComm (List.ofFn fun t ↦ shiftSeq a f (r (π t))) (g l) =
        ∑ k' ∈ U,
          (∏ u : Fin m, ((r u).choose (k' u) : ℂ) * a ^ (r u - k' u)) •
            nestedComm (List.ofFn fun t ↦ f (k' (π t))) (g l) := fun π ↦ by
    rw [show (fun t : Fin m ↦ shiftSeq a f (r (π t))) =
        fun t : Fin m ↦ ∑ k ∈ Finset.range (r (π t) + 1),
          (((r (π t)).choose k : ℂ) * a ^ (r (π t) - k)) • f k from rfl,
      nestedComm_ofFn_sum m (fun t ↦ Finset.range (r (π t) + 1))
        (fun t k ↦ ((r (π t)).choose k : ℂ) * a ^ (r (π t) - k)) f (g l)]
    symm
    refine Finset.sum_nbij (fun k' : Fin m → ℕ ↦ fun t ↦ k' (π t)) ?_ ?_ ?_ ?_
    · intro k' hk'
      rw [Fintype.mem_piFinset] at hk' ⊢
      exact fun t ↦ hk' (π t)
    · intro k₁ _ k₂ _ heq
      funext u
      simpa using congrFun heq (π.symm u)
    · intro k hk
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hk
      refine ⟨fun u ↦ k (π.symm u), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun u ↦ ?_),
        funext fun t ↦ by simp⟩
      simpa using hk (π.symm u)
    · intro k' _
      congr 1
      symm
      exact Equiv.prod_comp π (fun u ↦ ((r u).choose (k' u) : ℂ) * a ^ (r u - k' u))
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k' _ ↦ ?_
  rw [← Finset.smul_sum, hserre k' l, smul_zero]

end BinomialShiftHelpers

/-! ### Spectral Shift Endomorphism and Automorphism -/

section SpectralShift

variable {ι : Type*}

/-- The spectral shift $\mathbb{C}$-algebra endomorphism $\tau_a : Y(\mathfrak{g}) \to
Y(\mathfrak{g})$ sending each generator $Z_{i, r}$ ($Z \in \{X^+, X^-, H\}$) to
$\sum_{k = 0}^r \binom{r}{k} a^{r - k} Z_{i, k}$. -/
noncomputable def spectralShiftHom (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) :
    Yangian A d →ₐ[ℂ] Yangian A d :=
  lift
    (fun i r ↦ shiftSeq a (xPos A d i) r)
    (fun i r ↦ shiftSeq a (xNeg A d i) r)
    (fun i r ↦ shiftSeq a (hGen A d i) r)
    (fun i j r s ↦ shiftSeq_mul_comm a (hGen_mul_hGen i j) r s)
    (fun i j s ↦ by
      rw [shiftSeq_zero_right]
      exact zero_comm_shiftSeq a _ (hGen_zero_comm_xPos i j) s)
    (fun i j s ↦ by
      rw [shiftSeq_zero_right]
      exact zero_comm_shiftSeq a _ (hGen_zero_comm_xNeg i j) s)
    (fun i j r s ↦ shiftSeq_succ_comm_rel a _ (hGen_succ_comm_xPos i j) r s)
    (fun i j r s ↦ shiftSeq_succ_comm_rel a _ (hGen_succ_comm_xNeg i j) r s)
    (fun i r s ↦ shiftSeq_comm_same a (xPos_comm_xNeg_same i) r s)
    (fun hij r s ↦ sub_eq_zero.mpr <|
      shiftSeq_mul_comm a (fun k l ↦ sub_eq_zero.mp (xPos_comm_xNeg_ne hij k l)) r s)
    (fun i j r s ↦ shiftSeq_succ_comm_rel a _ (xPos_succ_comm_xPos i j) r s)
    (fun i j r s ↦ shiftSeq_succ_comm_rel a _ (xNeg_succ_comm_xNeg i j) r s)
    (fun hij r s ↦ shiftSeq_serre a (serre_xPos hij) r s)
    (fun hij r s ↦ shiftSeq_serre a (serre_xNeg hij) r s)

@[simp]
theorem spectralShiftHom_xPos (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (i : ι) (r : ℕ) :
    spectralShiftHom A d a (xPos A d i r) =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • xPos A d i k :=
  lift_xPos ..

@[simp]
theorem spectralShiftHom_xNeg (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (i : ι) (r : ℕ) :
    spectralShiftHom A d a (xNeg A d i r) =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • xNeg A d i k :=
  lift_xNeg ..

@[simp]
theorem spectralShiftHom_hGen (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (i : ι) (r : ℕ) :
    spectralShiftHom A d a (hGen A d i r) =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • hGen A d i k :=
  lift_hGen ..

/-- At shift parameter `0`, `spectralShiftHom` is the identity algebra endomorphism. -/
@[simp]
theorem spectralShiftHom_zero (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    spectralShiftHom A d 0 = AlgHom.id ℂ (Yangian A d) := by
  refine hom_ext (fun i r ↦ ?_) (fun i r ↦ ?_) (fun i r ↦ ?_)
  · exact (spectralShiftHom_xPos A d 0 i r).trans (shiftSeq_zero_left (xPos A d i) r)
  · exact (spectralShiftHom_xNeg A d 0 i r).trans (shiftSeq_zero_left (xNeg A d i) r)
  · exact (spectralShiftHom_hGen A d 0 i r).trans (shiftSeq_zero_left (hGen A d i) r)

/-- Spectral shift endomorphisms compose additively: $\tau_a \circ \tau_b = \tau_{a + b}$. -/
theorem spectralShiftHom_comp (A : Matrix ι ι ℤ) (d : ι → ℂ) (a b : ℂ) :
    (spectralShiftHom A d a).comp (spectralShiftHom A d b) = spectralShiftHom A d (a + b) := by
  refine hom_ext (fun i r ↦ ?_) (fun i r ↦ ?_) (fun i r ↦ ?_)
  · rw [AlgHom.comp_apply, spectralShiftHom_xPos, ← shiftSeq, algHom_shiftSeq,
      spectralShiftHom_xPos]
    simp only [spectralShiftHom_xPos]
    exact (shiftSeq_shiftSeq b a (xPos A d i) r).trans (by rw [add_comm]; rfl)
  · rw [AlgHom.comp_apply, spectralShiftHom_xNeg, ← shiftSeq, algHom_shiftSeq,
      spectralShiftHom_xNeg]
    simp only [spectralShiftHom_xNeg]
    exact (shiftSeq_shiftSeq b a (xNeg A d i) r).trans (by rw [add_comm]; rfl)
  · rw [AlgHom.comp_apply, spectralShiftHom_hGen, ← shiftSeq, algHom_shiftSeq,
      spectralShiftHom_hGen]
    simp only [spectralShiftHom_hGen]
    exact (shiftSeq_shiftSeq b a (hGen A d i) r).trans (by rw [add_comm]; rfl)

/-- The spectral shift $\mathbb{C}$-algebra automorphism
$\tau_a : Y(\mathfrak{g}) \xrightarrow{\sim} Y(\mathfrak{g})$ with inverse $\tau_{-a}$. -/
noncomputable def spectralShift (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) :
    Yangian A d ≃ₐ[ℂ] Yangian A d :=
  AlgEquiv.ofAlgHom (spectralShiftHom A d a) (spectralShiftHom A d (-a))
    (by rw [spectralShiftHom_comp, add_neg_cancel, spectralShiftHom_zero])
    (by rw [spectralShiftHom_comp, neg_add_cancel, spectralShiftHom_zero])

theorem spectralShift_def (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (y : Yangian A d) :
    spectralShift A d a y = spectralShiftHom A d a y := by rfl

@[simp]
theorem spectralShift_xPos (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (i : ι) (r : ℕ) :
    spectralShift A d a (xPos A d i r) =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • xPos A d i k :=
  spectralShiftHom_xPos A d a i r

@[simp]
theorem spectralShift_xNeg (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (i : ι) (r : ℕ) :
    spectralShift A d a (xNeg A d i r) =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • xNeg A d i k :=
  spectralShiftHom_xNeg A d a i r

@[simp]
theorem spectralShift_hGen (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (i : ι) (r : ℕ) :
    spectralShift A d a (hGen A d i r) =
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) • hGen A d i k :=
  spectralShiftHom_hGen A d a i r

@[simp]
theorem spectralShift_symm (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) :
    (spectralShift A d a).symm = spectralShift A d (-a) := by
  ext y; rfl

@[simp]
theorem spectralShift_zero (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    spectralShift A d 0 = AlgEquiv.refl := by
  ext y
  change spectralShiftHom A d 0 y = y
  rw [spectralShiftHom_zero, AlgHom.id_apply]

@[simp]
theorem spectralShift_trans (A : Matrix ι ι ℤ) (d : ι → ℂ) (a b : ℂ) :
    (spectralShift A d a).trans (spectralShift A d b) = spectralShift A d (a + b) := by
  ext y
  change ((spectralShiftHom A d b).comp (spectralShiftHom A d a)) y =
    spectralShiftHom A d (a + b) y
  rw [spectralShiftHom_comp, add_comm]

theorem spectralShift_comp_apply (A : Matrix ι ι ℤ) (d : ι → ℂ) (a b : ℂ) (y : Yangian A d) :
    spectralShift A d a (spectralShift A d b y) = spectralShift A d (a + b) y := by
  change ((spectralShiftHom A d a).comp (spectralShiftHom A d b)) y =
    spectralShiftHom A d (a + b) y
  rw [spectralShiftHom_comp]

/-- Compatibility of `spectralShiftHom` on $Y(\mathfrak{sl}_2)$ with evaluation homomorphisms:
composing the $2 \times 2$ matrix evaluation homomorphism `evalMatSl2 b` with
`spectralShiftHom sl2Cartan sl2Symm a` yields `evalMatSl2 (a + b)`. -/
theorem evalMatSl2_comp_spectralShiftHom (a b : ℂ) :
    (evalMatSl2 b).comp (spectralShiftHom sl2Cartan sl2Symm a) = evalMatSl2 (a + b) := by
  have hbinom : ∀ r : ℕ,
      ∑ k ∈ Finset.range (r + 1), ((r.choose k : ℂ) * a ^ (r - k)) * b ^ k = (a + b) ^ r :=
    fun r ↦ by
      rw [add_comm a b, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  refine sl2_hom_ext (fun r ↦ ?_) (fun r ↦ ?_) (fun r ↦ ?_)
  · rw [AlgHom.comp_apply, sl2E_def, spectralShiftHom_xPos, map_sum, ← sl2E_def, evalMatSl2_sl2E,
      ← hbinom r, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← sl2E_def, evalMatSl2_sl2E, smul_smul]
  · rw [AlgHom.comp_apply, sl2F_def, spectralShiftHom_xNeg, map_sum, ← sl2F_def, evalMatSl2_sl2F,
      ← hbinom r, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← sl2F_def, evalMatSl2_sl2F, smul_smul]
  · rw [AlgHom.comp_apply, sl2H_def, spectralShiftHom_hGen, map_sum, ← sl2H_def, evalMatSl2_sl2H,
      ← hbinom r, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← sl2H_def, evalMatSl2_sl2H, smul_smul]

end SpectralShift

/-! ### Shifted Highest Weights and Laurent Series Compatibility -/

section ShiftWeight

/-- Binomial spectral shift of a highest-weight sequence $\mu : \mathbb{N} \to \mathbb{C}$,
mapping $r \mapsto \sum_{k = 0}^r \binom{r}{k} a^{r - k} \mu_k$. -/
noncomputable def shiftWeight (a : ℂ) (μ : ℕ → ℂ) : ℕ → ℂ :=
  fun r ↦ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℂ) * a ^ (r - k) * μ k

theorem shiftWeight_def (a : ℂ) (μ : ℕ → ℂ) (r : ℕ) :
    shiftWeight a μ r = ∑ k ∈ Finset.range (r + 1), (r.choose k : ℂ) * a ^ (r - k) * μ k := by
  rfl

@[simp]
theorem shiftWeight_zero (μ : ℕ → ℂ) : shiftWeight 0 μ = μ :=
  funext (shiftSeq_zero_left μ)

/-- Additivity of `shiftWeight` in the shift parameter: shifting by `b` and then `a` equals
shifting by `a + b`. -/
theorem shiftWeight_add (a b : ℂ) (μ : ℕ → ℂ) :
    shiftWeight (a + b) μ = shiftWeight a (shiftWeight b μ) :=
  funext fun r ↦ (shiftSeq_shiftSeq a b μ r).symm

/-- Shifting the formal Laurent parameter by $-a$ (`u ↦ u - a`) transforms `weightSeries μ`
into `weightSeries (shiftWeight a μ)`. -/
theorem laurentShift_neg_weightSeries (a : ℂ) (μ : ℕ → ℂ) :
    laurentShift (-a) (weightSeries μ) = weightSeries (shiftWeight a μ) := by
  by_cases ha : a = 0
  · subst ha; rw [neg_zero, laurentShift_zero, shiftWeight_zero]
  · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    let F : LaurentSeries ℂ := laurentScale (-a)⁻¹ (inv_ne_zero hna) (weightSeries μ)
    have hF_lt : ∀ k : ℤ, k < -(0 : ℤ) → F.coeff k = 0 := fun k hk ↦ by
      rw [neg_zero] at hk
      rw [laurentScale_coeff, weightSeries_coeff_neg μ hk, mul_zero]
    have hscale : laurentShift (-a) (weightSeries μ) =
        laurentScale (-a) hna (laurentShift 1 F) := by
      have h1 := laurentScale_laurentShift (-a) hna 1 F
      rw [one_mul] at h1
      have hF : laurentScale (-a) hna F = weightSeries μ := by
        ext m; rw [laurentScale_coeff, laurentScale_coeff, ← mul_assoc, ← mul_zpow,
          mul_inv_cancel₀ hna, one_zpow, one_mul]
      rw [hF] at h1; exact h1.symm
    rw [hscale]
    ext m
    cases m with
    | negSucc k =>
      rw [laurentScale_coeff, laurentShift_one_coeff_lt hF_lt (by simp), mul_zero,
        weightSeries_coeff_neg _ (Int.negSucc_lt_zero k)]
    | ofNat k =>
      cases k with
      | zero =>
        rw [Int.ofNat_eq_natCast, Nat.cast_zero, laurentScale_coeff, weightSeries_coeff_zero,
          zpow_zero, one_mul, show (0 : ℤ) = -((0 : ℕ) : ℤ) by simp,
          laurentShift_one_coeff_neg_nat hF_lt (le_refl 0)]
        simp [F]
      | succ r =>
        rw [Int.ofNat_eq_natCast, laurentScale_coeff, weightSeries_coeff_succ,
          laurentShift_one_coeff_pos hF_lt (by omega), zpow_natCast, Finset.mul_sum,
          shiftWeight_def]
        have hbij : Finset.Icc 1 (r + 1) = (Finset.range (r + 1)).image (· + 1) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨t - 1, by omega, by omega⟩,
            by rintro ⟨k, hk, rfl⟩; omega⟩
        rw [hbij, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [show r + 1 - 1 = r by omega, show r + 1 - (k + 1) = r - k by omega,
          Nat.choose_symm (by omega : k ≤ r), laurentScale_coeff, zpow_natCast,
          weightSeries_coeff_succ]
        have h1 : (-a) ^ (k + 1) * (-a)⁻¹ ^ (k + 1) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hna, one_pow]
        have h2 : (-a) ^ (r - k) * (-1 : ℂ) ^ (r - k) = a ^ (r - k) := by
          rw [← mul_pow, show (-a) * (-1 : ℂ) = a by ring]
        have hpow : (-a) ^ (r + 1) * (-a)⁻¹ ^ (k + 1) * (-1 : ℂ) ^ (r - k) = a ^ (r - k) := by
          calc (-a) ^ (r + 1) * (-a)⁻¹ ^ (k + 1) * (-1 : ℂ) ^ (r - k)
              = ((-a) ^ (r - k) * (-1 : ℂ) ^ (r - k)) *
                  ((-a) ^ (k + 1) * (-a)⁻¹ ^ (k + 1)) := by
                rw [show r + 1 = (r - k) + (k + 1) by omega, pow_add]; ring
            _ = a ^ (r - k) := by rw [h1, h2, mul_one]
        linear_combination (r.choose k : ℂ) * μ k * hpow

/-- If `P` is the Drinfeld polynomial of `μ` at shift parameter `c`, then `P(u - a)` is the
Drinfeld polynomial of `shiftWeight a μ` at shift parameter `c`. -/
theorem hasDrinfeldPoly_shiftWeight {c : ℂ} (a : ℂ) {μ : ℕ → ℂ} {P : Polynomial ℂ}
    (hP : HasDrinfeldPoly c μ P) :
    HasDrinfeldPoly c (shiftWeight a μ) (P.comp (Polynomial.X - Polynomial.C a)) := by
  rw [hasDrinfeldPoly_iff_mul] at hP ⊢
  refine ⟨hP.1.comp (Polynomial.monic_X_sub_C a)
    (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero), ?_⟩
  have hcomp : polyToLaurent (P.comp (Polynomial.X - Polynomial.C a)) =
      laurentShift (-a) (polyToLaurent P) := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, ← laurentShift_polyToLaurent]
  rw [hcomp, laurentShift_comp_apply, add_comm (-a) c, ← laurentShift_comp_apply,
    hP.2, map_mul, laurentShift_neg_weightSeries]

end ShiftWeight

/-! ### Pullback Module Along `spectralShift` -/

section PullbackModule

/-- Pullback of a representation carrier `V` along the spectral shift automorphism
`spectralShift A d a` of `Yangian A d`. -/
@[ext]
structure SpectralShiftModule {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ)
    (V : Type*) where
  /-- Wrap an element of `V` in `SpectralShiftModule A d a V`. -/
  ofVec ::
  /-- The underlying vector in `V`. -/
  toVec : V

section ModuleInstances

variable {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (a : ℂ) (V : Type*)

/-- Additive commutative group structure on `SpectralShiftModule A d a V`. -/
instance instAddCommGroupSpectralShiftModule [AddCommGroup V] :
    AddCommGroup (SpectralShiftModule A d a V) where
  add u v := ⟨u.toVec + v.toVec⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toVec⟩
  sub u v := ⟨u.toVec - v.toVec⟩
  nsmul n u := ⟨n • u.toVec⟩
  zsmul z u := ⟨z • u.toVec⟩
  add_assoc _ _ _ := SpectralShiftModule.ext (add_assoc _ _ _)
  zero_add _ := SpectralShiftModule.ext (zero_add _)
  add_zero _ := SpectralShiftModule.ext (add_zero _)
  sub_eq_add_neg _ _ := SpectralShiftModule.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := SpectralShiftModule.ext (zero_smul ℕ _)
  nsmul_succ n u := SpectralShiftModule.ext (succ_nsmul u.toVec n)
  zsmul_zero' _ := SpectralShiftModule.ext (zero_smul ℤ _)
  zsmul_succ' n u := SpectralShiftModule.ext (SubNegMonoid.zsmul_succ' n u.toVec)
  zsmul_neg' n u := SpectralShiftModule.ext (SubNegMonoid.zsmul_neg' n u.toVec)
  neg_add_cancel _ := SpectralShiftModule.ext (neg_add_cancel _)
  add_comm _ _ := SpectralShiftModule.ext (add_comm _ _)

@[simp]
theorem spectralShiftModule_zero_toVec [AddCommGroup V] :
    (0 : SpectralShiftModule A d a V).toVec = 0 := by rfl

@[simp]
theorem spectralShiftModule_add_toVec [AddCommGroup V] (u v : SpectralShiftModule A d a V) :
    (u + v).toVec = u.toVec + v.toVec := by rfl

@[simp]
theorem spectralShiftModule_neg_toVec [AddCommGroup V] (u : SpectralShiftModule A d a V) :
    (-u).toVec = -u.toVec := by rfl

@[simp]
theorem spectralShiftModule_sub_toVec [AddCommGroup V] (u v : SpectralShiftModule A d a V) :
    (u - v).toVec = u.toVec - v.toVec := by rfl

@[simp]
theorem spectralShiftModule_ofVec_eq_zero [AddCommGroup V] {v : V} :
    (SpectralShiftModule.ofVec v : SpectralShiftModule A d a V) = 0 ↔ v = 0 :=
  ⟨congrArg SpectralShiftModule.toVec, fun h ↦ SpectralShiftModule.ext h⟩

/-- Complex vector space structure on `SpectralShiftModule A d a V`. -/
instance instModuleComplexSpectralShiftModule [AddCommGroup V] [Module ℂ V] :
    Module ℂ (SpectralShiftModule A d a V) where
  smul c u := ⟨c • u.toVec⟩
  one_smul _ := SpectralShiftModule.ext (one_smul ℂ _)
  mul_smul _ _ _ := SpectralShiftModule.ext (mul_smul _ _ _)
  smul_zero _ := SpectralShiftModule.ext (smul_zero _)
  zero_smul _ := SpectralShiftModule.ext (zero_smul ℂ _)
  smul_add _ _ _ := SpectralShiftModule.ext (smul_add _ _ _)
  add_smul _ _ _ := SpectralShiftModule.ext (add_smul _ _ _)

@[simp]
theorem spectralShiftModule_complex_smul_toVec [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (u : SpectralShiftModule A d a V) :
    (c • u).toVec = c • u.toVec := by rfl

/-- The canonical $\mathbb{C}$-linear equivalence `V ≃ₗ[ℂ] SpectralShiftModule A d a V`. -/
def spectralShiftLinearEquiv [AddCommGroup V] [Module ℂ V] :
    V ≃ₗ[ℂ] SpectralShiftModule A d a V where
  toFun := SpectralShiftModule.ofVec
  invFun := SpectralShiftModule.toVec
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem spectralShiftLinearEquiv_apply [AddCommGroup V] [Module ℂ V] (v : V) :
    spectralShiftLinearEquiv A d a V v = SpectralShiftModule.ofVec v := by rfl

@[simp]
theorem spectralShiftLinearEquiv_symm_apply [AddCommGroup V] [Module ℂ V]
    (u : SpectralShiftModule A d a V) :
    (spectralShiftLinearEquiv A d a V).symm u = u.toVec := by rfl

/-- Nontriviality of `SpectralShiftModule A d a V` inherited from `V`. -/
instance instNontrivialSpectralShiftModule [Nontrivial V] :
    Nontrivial (SpectralShiftModule A d a V) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨⟨u⟩, ⟨v⟩, fun h ↦ huv (congrArg SpectralShiftModule.toVec h)⟩

/-- Finite-dimensionality over `ℂ` of `SpectralShiftModule A d a V` inherited from `V`. -/
instance instModuleFiniteSpectralShiftModule [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] :
    Module.Finite ℂ (SpectralShiftModule A d a V) :=
  Module.Finite.equiv (spectralShiftLinearEquiv A d a V)

/-- Pullback `Yangian A d`-module structure on `SpectralShiftModule A d a V` via
`y • u := ⟨spectralShift A d a y • u.toVec⟩`. -/
noncomputable instance instModuleYangianSpectralShiftModule [AddCommGroup V]
    [Module (Yangian A d) V] : Module (Yangian A d) (SpectralShiftModule A d a V) where
  smul y u := ⟨spectralShift A d a y • u.toVec⟩
  one_smul u := SpectralShiftModule.ext (by
    change spectralShift A d a 1 • u.toVec = u.toVec
    rw [map_one, one_smul])
  mul_smul x y u := SpectralShiftModule.ext (by
    change spectralShift A d a (x * y) • u.toVec =
      spectralShift A d a x • (spectralShift A d a y • u.toVec)
    rw [map_mul, mul_smul])
  smul_zero y := SpectralShiftModule.ext (smul_zero (spectralShift A d a y))
  smul_add y u v := SpectralShiftModule.ext (smul_add (spectralShift A d a y) u.toVec v.toVec)
  add_smul x y u := SpectralShiftModule.ext (by
    change spectralShift A d a (x + y) • u.toVec =
      spectralShift A d a x • u.toVec + spectralShift A d a y • u.toVec
    rw [map_add, add_smul])
  zero_smul u := SpectralShiftModule.ext (by
    change spectralShift A d a 0 • u.toVec = 0
    rw [map_zero, zero_smul])

@[simp]
theorem spectralShiftModule_yangian_smul_toVec [AddCommGroup V] [Module (Yangian A d) V]
    (y : Yangian A d) (u : SpectralShiftModule A d a V) :
    (y • u).toVec = spectralShift A d a y • u.toVec := by rfl

/-- Scalar-tower compatibility between `ℂ` and `Yangian A d` on `SpectralShiftModule A d a V`. -/
instance instIsScalarTowerSpectralShiftModule [AddCommGroup V] [Module ℂ V]
    [Module (Yangian A d) V] [IsScalarTower ℂ (Yangian A d) V] :
    IsScalarTower ℂ (Yangian A d) (SpectralShiftModule A d a V) where
  smul_assoc c y u := SpectralShiftModule.ext (by
    change spectralShift A d a (c • y) • u.toVec = c • (spectralShift A d a y • u.toVec)
    rw [map_smul, smul_assoc])

/-- Order isomorphism between `Yangian A d`-submodules of `SpectralShiftModule A d a V` and
`Yangian A d`-submodules of `V`. -/
noncomputable def spectralShiftSubmoduleOrderIso [AddCommGroup V] [Module (Yangian A d) V] :
    Submodule (Yangian A d) (SpectralShiftModule A d a V) ≃o Submodule (Yangian A d) V where
  toFun S :=
    { carrier := {v : V | (SpectralShiftModule.ofVec v : SpectralShiftModule A d a V) ∈ S}
      zero_mem' := S.zero_mem
      add_mem' hu hv := S.add_mem hu hv
      smul_mem' y v hv := by
        have h1 := S.smul_mem (spectralShift A d (-a) y) hv
        have heq : (spectralShift A d (-a) y •
            (SpectralShiftModule.ofVec v : SpectralShiftModule A d a V)) =
            SpectralShiftModule.ofVec (y • v) := by
          ext; simp [spectralShift_comp_apply]
        rwa [heq] at h1 }
  invFun T :=
    { carrier := {u : SpectralShiftModule A d a V | u.toVec ∈ T}
      zero_mem' := T.zero_mem
      add_mem' hu hv := T.add_mem hu hv
      smul_mem' y u hu := T.smul_mem (spectralShift A d a y) hu }
  left_inv S := by ext u; rfl
  right_inv T := by ext v; rfl
  map_rel_iff' := by
    intro S₁ S₂
    exact ⟨fun h u hu ↦ h hu, fun h v hv ↦ h hv⟩

/-- `SpectralShiftModule A d a V` is a simple `Yangian A d`-module if and only if `V` is simple. -/
theorem isSimpleModule_spectralShiftModule_iff [AddCommGroup V] [Module (Yangian A d) V] :
    IsSimpleModule (Yangian A d) (SpectralShiftModule A d a V) ↔
      IsSimpleModule (Yangian A d) V := by
  let e := spectralShiftSubmoduleOrderIso A d a V
  simp only [isSimpleModule_iff]
  constructor
  · intro hS
    have _ : Nontrivial (Submodule (Yangian A d) V) :=
      ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (by simpa only [map_bot, map_top] using congrArg e.symm h)⟩⟩
    refine ⟨fun T ↦ ?_⟩
    rcases hS.eq_bot_or_eq_top (e.symm T) with hb | ht
    · left; exact e.symm.injective (hb.trans e.symm.map_bot.symm)
    · right; exact e.symm.injective (ht.trans e.symm.map_top.symm)
  · intro hV
    have _ : Nontrivial (Submodule (Yangian A d) (SpectralShiftModule A d a V)) :=
      ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (by simpa only [map_bot, map_top] using congrArg e h)⟩⟩
    refine ⟨fun S ↦ ?_⟩
    rcases hV.eq_bot_or_eq_top (e S) with hb | ht
    · left; exact e.injective (hb.trans e.map_bot.symm)
    · right; exact e.injective (ht.trans e.map_top.symm)

/-- Simplicity of `SpectralShiftModule A d a V` as a `Yangian A d`-module inherited from `V`. -/
instance instIsSimpleModuleSpectralShiftModule [AddCommGroup V] [Module (Yangian A d) V]
    [IsSimpleModule (Yangian A d) V] :
    IsSimpleModule (Yangian A d) (SpectralShiftModule A d a V) :=
  (isSimpleModule_spectralShiftModule_iff A d a V).mpr inferInstance

private lemma span_singleton_spectralShiftModule_eq_top_iff [AddCommGroup V]
    [Module (Yangian A d) V] (v : V) :
    Submodule.span (Yangian A d)
        ({(SpectralShiftModule.ofVec v : SpectralShiftModule A d a V)} :
          Set (SpectralShiftModule A d a V)) = ⊤ ↔
      Submodule.span (Yangian A d) ({v} : Set V) = ⊤ := by
  simp only [eq_top_iff]
  constructor
  · intro h w _
    have hm := h (Submodule.mem_top (x := (SpectralShiftModule.ofVec w :
      SpectralShiftModule A d a V)))
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hm
    exact Submodule.mem_span_singleton.mpr
      ⟨spectralShift A d a y, congrArg SpectralShiftModule.toVec hy⟩
  · intro h u _
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp (h (Submodule.mem_top (x := u.toVec)))
    refine Submodule.mem_span_singleton.mpr ⟨spectralShift A d (-a) y, ?_⟩
    ext
    simpa [spectralShift_comp_apply] using hy

end ModuleInstances

section HighestWeightTransfer

variable {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V] [IsScalarTower ℂ (Yangian A d) V]

/-- If `v : V` is a primitive vector of weight `μ`, then `ofVec v` in
`SpectralShiftModule A d a V` is a primitive vector of weight `fun i ↦ shiftWeight a (μ i)`. -/
theorem isPrimitiveVector_spectralShiftModule (a : ℂ) {μ : ι → ℕ → ℂ} {v : V}
    (hv : IsPrimitiveVector A d μ v) :
    IsPrimitiveVector A d (fun i ↦ shiftWeight a (μ i))
      (SpectralShiftModule.ofVec v : SpectralShiftModule A d a V) := by
  rw [isPrimitiveVector_iff] at hv ⊢
  refine ⟨(spectralShiftModule_ofVec_eq_zero A d a V).not.mpr hv.1, fun i r ↦ ?_, fun i r ↦ ?_⟩
  · ext
    rw [spectralShiftModule_yangian_smul_toVec, spectralShiftModule_complex_smul_toVec,
      spectralShift_hGen, Finset.sum_smul, shiftWeight_def, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_assoc, hv.2.1 i k, smul_smul]
  · ext
    rw [spectralShiftModule_yangian_smul_toVec, spectralShiftModule_zero_toVec,
      spectralShift_xPos, Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [smul_assoc, hv.2.2 i k, smul_zero]

/-- Equivalence characterizing primitive vectors in `SpectralShiftModule A d a V`: `ofVec v` is
primitive of weight `fun i ↦ shiftWeight a (μ i)` if and only if `v` is primitive of weight `μ`. -/
theorem isPrimitiveVector_spectralShiftModule_iff (a : ℂ) {μ : ι → ℕ → ℂ} {v : V} :
    IsPrimitiveVector A d (fun i ↦ shiftWeight a (μ i))
        (SpectralShiftModule.ofVec v : SpectralShiftModule A d a V) ↔
      IsPrimitiveVector A d μ v := by
  refine ⟨fun hu ↦ ?_, isPrimitiveVector_spectralShiftModule a⟩
  have hu' := isPrimitiveVector_spectralShiftModule (-a) hu
  rw [isPrimitiveVector_iff] at hu hu' ⊢
  refine ⟨fun h0 ↦ hu.1 (by simp [h0]), fun i r ↦ ?_, fun i r ↦ ?_⟩
  · have hh := congrArg (SpectralShiftModule.toVec ∘ SpectralShiftModule.toVec) (hu'.2.1 i r)
    dsimp only [Function.comp_apply] at hh
    rw [spectralShiftModule_yangian_smul_toVec, spectralShiftModule_yangian_smul_toVec,
      spectralShift_comp_apply, add_neg_cancel, spectralShift_zero, AlgEquiv.coe_refl, id_eq,
      spectralShiftModule_complex_smul_toVec, spectralShiftModule_complex_smul_toVec,
      ← shiftWeight_add, neg_add_cancel, shiftWeight_zero] at hh
    exact hh
  · have hp := congrArg (SpectralShiftModule.toVec ∘ SpectralShiftModule.toVec) (hu'.2.2 i r)
    dsimp only [Function.comp_apply] at hp
    rw [spectralShiftModule_yangian_smul_toVec, spectralShiftModule_yangian_smul_toVec,
      spectralShift_comp_apply, add_neg_cancel, spectralShift_zero, AlgEquiv.coe_refl, id_eq,
      spectralShiftModule_zero_toVec, spectralShiftModule_zero_toVec] at hp
    exact hp

/-- Equivalence characterizing highest-weight vectors in `SpectralShiftModule A d a V`. -/
theorem isHighestWeightVector_spectralShiftModule_iff (a : ℂ) {μ : ι → ℕ → ℂ} {v : V} :
    IsHighestWeightVector A d (fun i ↦ shiftWeight a (μ i))
        (SpectralShiftModule.ofVec v : SpectralShiftModule A d a V) ↔
      IsHighestWeightVector A d μ v := by
  rw [isHighestWeightVector_iff, isHighestWeightVector_iff,
    isPrimitiveVector_spectralShiftModule_iff,
    span_singleton_spectralShiftModule_eq_top_iff A d a V v]

/-- If `v : V` is a highest-weight vector of weight `μ`, then `ofVec v` in
`SpectralShiftModule A d a V` is a highest-weight vector of weight `fun i ↦ shiftWeight a (μ i)`. -/
theorem isHighestWeightVector_spectralShiftModule (a : ℂ) {μ : ι → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector A d μ v) :
    IsHighestWeightVector A d (fun i ↦ shiftWeight a (μ i))
      (SpectralShiftModule.ofVec v : SpectralShiftModule A d a V) :=
  (isHighestWeightVector_spectralShiftModule_iff a).mpr hv

/-- Equivalence characterizing highest-weight modules under `SpectralShiftModule A d a`. -/
theorem isHighestWeightModule_spectralShiftModule_iff (a : ℂ) {μ : ι → ℕ → ℂ} :
    IsHighestWeightModule A d (SpectralShiftModule A d a V) (fun i ↦ shiftWeight a (μ i)) ↔
      IsHighestWeightModule A d V μ := by
  rw [isHighestWeightModule_iff, isHighestWeightModule_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.toVec, (isHighestWeightVector_spectralShiftModule_iff a).mp hu⟩,
    fun ⟨v, hv⟩ ↦ ⟨SpectralShiftModule.ofVec v, isHighestWeightVector_spectralShiftModule a hv⟩⟩

/-- If `V` is a highest-weight `Yangian A d`-module of weight `μ`, then
`SpectralShiftModule A d a V` is a highest-weight `Yangian A d`-module of weight
`fun i ↦ shiftWeight a (μ i)`. -/
theorem isHighestWeightModule_spectralShiftModule (a : ℂ) {μ : ι → ℕ → ℂ}
    (hV : IsHighestWeightModule A d V μ) :
    IsHighestWeightModule A d (SpectralShiftModule A d a V) (fun i ↦ shiftWeight a (μ i)) :=
  (isHighestWeightModule_spectralShiftModule_iff a).mpr hV

end HighestWeightTransfer

end PullbackModule

end Yangian
