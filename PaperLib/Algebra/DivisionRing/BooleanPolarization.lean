/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Bounded-Degree Boolean Polynomials and Characteristic-Two Polarization

This module develops bounded-degree boolean polynomials on finite subset cubes and
characteristic-$2$ multilinear boolean-cube polarization for associative semirings:
1. **Bounded-degree boolean polynomials** (`PaperLib.Algebra.BooleanPolarization.IsBoolPolyDegLe`):
   maps $F : \mathcal{P}(\mathrm{Fin}\, d) \to A$ into an additive commutative monoid $A$
   expressible as subset-monomial sums $\sum_{I \subseteq U} c_I$ supported on $|I| \le k$, closed
   under pointwise congruence, degree monotonicity, addition, constants, subset-linear sums,
   additive monoid homomorphisms, semiring multiplication, powers, and binomial-tail decomposition.
2. **Characteristic-$2$ boolean-cube vanishing and word polarization**: vanishing of
   $\sum_{U \subseteq \mathrm{Fin}\, d} F(U)$ in characteristic $2$ whenever $k < d$
   (`PaperLib.Algebra.BooleanPolarization.IsBoolPolyDegLe.sum_eq_zero`), together with ordered
   monoid word products `PaperLib.Algebra.BooleanPolarization.finWord` and symmetric polarization
   $\sum_{U \subseteq \mathrm{Fin}\, m} \prod_{i < m} (\sum_{r \in U} a_{i, r}) =
   \sum_{\sigma \in S_m} a_{0, \sigma(0)} \cdots a_{m-1, \sigma(m-1)}$
   (`PaperLib.Algebra.BooleanPolarization.sum_bool_cube_finWord_eq_sum_perm`).
3. **Characteristic-$2$ power and anticommutator polarization**: general boolean-cube vanishing of
   $\sum_{U \subseteq \mathrm{Fin}\, m} \sum_{V \subseteq \mathrm{Fin}\, r}
   (u_U + x_V)^{2^i} \varphi(u_U + x_V)$ under boolean degree bounds ($2 \le m$,
   $2^{i-1} + 1 < m$ for $i \ge 1$, $1 \le r$ for $i = 0$), reduction of
   $(u_U + x_V)^{2 d} \varphi(u_U + x_V)$ to the polarized anticommutator sum over
   $S_{d+1} \times S_d$
   (`PaperLib.Algebra.BooleanPolarization.sum_bool_cube_pow_two_mul_eq_sum_perm`),
   and vanishing for arbitrary lower-exponent $2$-power sums
   $\varphi(z^2) = \bigl(\sum_{i \in S} z^{2^i} + z^{2 d}\bigr) \varphi(z)$
   (`PaperLib.Algebra.BooleanPolarization.sum_perm_derivation_eq_zero_of_apply_sq_eq_sum`).
4. **Two-term Frobenius-sum specialization**: specialization to
   $\varphi(z^2) = (z^{2^i} + z^{2^k}) \varphi(z)$ at $d = 2^{k - 1}$
   (`PaperLib.Algebra.BooleanPolarization.sum_perm_derivation_eq_zero_of_apply_sq`).
5. **Concrete witnesses on $\mathbb{F}_2$**: positive and sharpness witnesses for
   `PaperLib.Algebra.BooleanPolarization.IsBoolPolyDegLe` and
   `PaperLib.Algebra.BooleanPolarization.IsBoolPolyDegLe.sum_eq_zero` on `ZMod 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `PaperLib.Algebra.BooleanPolarization.IsBoolPolyDegLe`,
  `PaperLib.Algebra.BooleanPolarization.IsBoolPolyDegLe.sum_eq_zero`
- `PaperLib.Algebra.BooleanPolarization.finWord`,
  `PaperLib.Algebra.BooleanPolarization.sum_bool_cube_finWord_eq_sum_perm`
- `PaperLib.Algebra.BooleanPolarization.sum_bool_cube_pow_two_pow_mul_eq_zero`,
  `PaperLib.Algebra.BooleanPolarization.sum_bool_cube_pow_two_mul_eq_sum_perm`,
  `PaperLib.Algebra.BooleanPolarization.sum_perm_derivation_eq_zero_of_apply_sq_eq_sum`
- `PaperLib.Algebra.BooleanPolarization.sum_perm_derivation_eq_zero_of_apply_sq`
- `PaperLib.Algebra.BooleanPolarization.isBoolPolyDegLe_one_sum_zmod_two`,
  `PaperLib.Algebra.BooleanPolarization.not_isBoolPolyDegLe_one_indicator_univ_zmod_two`
-/

public section

namespace PaperLib.Algebra.BooleanPolarization

section BoundedDegreeBooleanPolynomials

/-- A function $F : \mathcal{P}(\mathrm{Fin}\, d) \to A$ is a boolean polynomial of degree at most
$k$ if $F(U) = \sum_{I \subseteq U} c_I$ for coefficients $c_I \in A$ vanishing whenever
$|I| > k$. -/
@[expose]
def IsBoolPolyDegLe {d : ℕ} {A : Type*} [AddCommMonoid A] (k : ℕ)
    (F : Finset (Fin d) → A) : Prop :=
  ∃ c : Finset (Fin d) → A, (∀ I : Finset (Fin d), k < I.card → c I = 0) ∧
    ∀ U : Finset (Fin d), F U = ∑ I ∈ U.powerset, c I

/-- Unfolding equivalence for `IsBoolPolyDegLe` in terms of subset-monomial coefficients vanishing
above cardinality $k$. -/
lemma isBoolPolyDegLe_iff {d : ℕ} {A : Type*} [AddCommMonoid A] (k : ℕ)
    (F : Finset (Fin d) → A) :
    IsBoolPolyDegLe k F ↔ ∃ c : Finset (Fin d) → A,
      (∀ I : Finset (Fin d), k < I.card → c I = 0) ∧
        ∀ U : Finset (Fin d), F U = ∑ I ∈ U.powerset, c I :=
  Iff.rfl

/-- The zero function on $\mathcal{P}(\mathrm{Fin}\, d)$ has boolean degree $\le k$ for every
$k$. -/
lemma IsBoolPolyDegLe.zero {d : ℕ} {A : Type*} [AddCommMonoid A] (k : ℕ) :
    IsBoolPolyDegLe k (fun _ : Finset (Fin d) ↦ (0 : A)) :=
  ⟨0, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- If $F, G : \mathcal{P}(\mathrm{Fin}\, d) \to A$ agree pointwise and $F$ has boolean degree at
most $k$, then $G$ has boolean degree at most $k$. -/
lemma IsBoolPolyDegLe.congr {d k : ℕ} {A : Type*} [AddCommMonoid A] {F G : Finset (Fin d) → A}
    (hF : IsBoolPolyDegLe k F) (hFG : ∀ U : Finset (Fin d), F U = G U) :
    IsBoolPolyDegLe k G := by
  rcases hF with ⟨c, hc, hF⟩
  exact ⟨c, hc, fun U ↦ (hFG U).symm.trans (hF U)⟩

/-- If $F : \mathcal{P}(\mathrm{Fin}\, d) \to A$ has boolean degree at most $k_1$ and $k_1 \le k_2$,
then $F$ has boolean degree at most $k_2$. -/
lemma IsBoolPolyDegLe.mono {d k₁ k₂ : ℕ} {A : Type*} [AddCommMonoid A] {F : Finset (Fin d) → A}
    (h : IsBoolPolyDegLe k₁ F) (hle : k₁ ≤ k₂) : IsBoolPolyDegLe k₂ F := by
  rcases h with ⟨c, hc, hF⟩
  exact ⟨c, fun I hI ↦ hc I (hle.trans_lt hI), hF⟩

/-- If $F, G : \mathcal{P}(\mathrm{Fin}\, d) \to A$ have boolean degree at most $k$, then
$U \mapsto F(U) + G(U)$ has boolean degree at most $k$. -/
lemma IsBoolPolyDegLe.add {d k : ℕ} {A : Type*} [AddCommMonoid A] {F G : Finset (Fin d) → A}
    (hF : IsBoolPolyDegLe k F) (hG : IsBoolPolyDegLe k G) :
    IsBoolPolyDegLe k (fun U ↦ F U + G U) := by
  rcases hF with ⟨c₁, hc₁, hF⟩
  rcases hG with ⟨c₂, hc₂, hG⟩
  refine ⟨fun I ↦ c₁ I + c₂ I, fun I hI ↦ by dsimp only; rw [hc₁ I hI, hc₂ I hI, add_zero],
    fun U ↦ ?_⟩
  dsimp only
  rw [hF U, hG U, ← Finset.sum_add_distrib]

/-- Every constant function on $\mathcal{P}(\mathrm{Fin}\, d)$ has boolean degree $0$. -/
lemma IsBoolPolyDegLe.const {d : ℕ} {A : Type*} [AddCommMonoid A] (a : A) :
    IsBoolPolyDegLe 0 (fun _ : Finset (Fin d) ↦ a) := by
  refine ⟨fun I ↦ if I = ∅ then a else 0, fun I hI ↦ ?_, fun U ↦ ?_⟩
  · have hne : I ≠ ∅ := fun h0 ↦ by simp [h0] at hI
    simp [hne]
  · dsimp only
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro I _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.empty_mem_powerset U) hmem

/-- Every subset-linear sum $U \mapsto \sum_{r \in U} u_r$ has boolean degree $\le k$ whenever
$1 \le k$. -/
lemma IsBoolPolyDegLe.linear {d k : ℕ} {A : Type*} [AddCommMonoid A] (hk : 1 ≤ k)
    (u : Fin d → A) : IsBoolPolyDegLe k (fun U ↦ ∑ r ∈ U, u r) := by
  refine ⟨fun I ↦ ∑ r : Fin d, if I = {r} then u r else 0, fun I hI ↦ ?_, fun U ↦ ?_⟩
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : I ≠ {r} := by
      rintro rfl
      rw [Finset.card_singleton] at hI
      omega
    simp [hne]
  · dsimp only
    rw [Finset.sum_comm]
    have hstep : (∑ x : Fin d, ∑ I ∈ U.powerset, if I = {x} then u x else 0) =
        ∑ x : Fin d, if x ∈ U then u x else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_powerset]
    rw [hstep, ← Finset.sum_filter]
    congr 1; ext r; simp

/-- If $F : \mathcal{P}(\mathrm{Fin}\, d) \to A$ has boolean degree at most $k$ and
$\varphi : A \to+ B$ is an additive monoid homomorphism, then $\varphi \circ F$ has boolean degree
at most $k$. -/
lemma IsBoolPolyDegLe.comp_addMonoidHom {d k : ℕ} {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {F : Finset (Fin d) → A} (hF : IsBoolPolyDegLe k F) (φ : A →+ B) :
    IsBoolPolyDegLe k (fun U ↦ φ (F U)) := by
  rcases hF with ⟨c, hc, hF⟩
  refine ⟨fun I ↦ φ (c I), fun I hI ↦ by dsimp only; rw [hc I hI, map_zero], fun U ↦ ?_⟩
  dsimp only
  rw [hF U, map_sum]

/-- Over any semiring $R$, if $F, G : \mathcal{P}(\mathrm{Fin}\, d) \to R$ have boolean degrees at
most $k_1$ and $k_2$, then $U \mapsto F(U) G(U)$ has boolean degree at most $k_1 + k_2$. -/
lemma IsBoolPolyDegLe.mul {R : Type*} [Semiring R] {d k₁ k₂ : ℕ} {F G : Finset (Fin d) → R}
    (hF : IsBoolPolyDegLe k₁ F) (hG : IsBoolPolyDegLe k₂ G) :
    IsBoolPolyDegLe (k₁ + k₂) (fun U ↦ F U * G U) := by
  rcases hF with ⟨c₁, hc₁, hF⟩
  rcases hG with ⟨c₂, hc₂, hG⟩
  refine ⟨fun K ↦ ∑ p ∈ (K.powerset ×ˢ K.powerset).filter (fun p ↦ p.1 ∪ p.2 = K),
      c₁ p.1 * c₂ p.2, fun K hK ↦ ?_, fun U ↦ ?_⟩
  · dsimp only
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hunion : p.1 ∪ p.2 = K := (Finset.mem_filter.mp hp).2
    have hcard : K.card ≤ p.1.card + p.2.card := hunion ▸ Finset.card_union_le p.1 p.2
    by_cases h1 : k₁ < p.1.card
    · rw [hc₁ p.1 h1, zero_mul]
    · have h2 : k₂ < p.2.card := by omega
      rw [hc₂ p.2 h2, mul_zero]
  · dsimp only
    rw [hF U, hG U, Finset.sum_mul_sum, ← Finset.sum_product']
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := U.powerset ×ˢ U.powerset) (t := U.powerset) (g := fun p ↦ p.1 ∪ p.2)
      (fun p hp ↦ Finset.mem_powerset.mpr (Finset.union_subset
        (Finset.mem_powerset.mp (Finset.mem_product.mp hp).1)
        (Finset.mem_powerset.mp (Finset.mem_product.mp hp).2)))
      (fun p ↦ c₁ p.1 * c₂ p.2)).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun K hKU ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨I, J⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨fun ⟨⟨_, _⟩, hIJ⟩ ↦ ⟨⟨hIJ ▸ Finset.subset_union_left,
      hIJ ▸ Finset.subset_union_right⟩, hIJ⟩, fun ⟨⟨hIK, hJK⟩, hIJ⟩ ↦
      ⟨⟨hIK.trans (Finset.mem_powerset.mp hKU), hJK.trans (Finset.mem_powerset.mp hKU)⟩, hIJ⟩⟩

/-- Over any semiring $R$, if $F : \mathcal{P}(\mathrm{Fin}\, d) \to R$ has boolean degree at most
$k$, then $U \mapsto F(U)^m$ has boolean degree at most $m k$ for every $m \in \mathbb{N}$. -/
lemma IsBoolPolyDegLe.pow {R : Type*} [Semiring R] {d k : ℕ} {F : Finset (Fin d) → R}
    (hF : IsBoolPolyDegLe k F) (m : ℕ) : IsBoolPolyDegLe (m * k) (fun U ↦ F U ^ m) := by
  induction m with
  | zero => simpa using IsBoolPolyDegLe.const (d := d) (1 : R)
  | succ m ih =>
    have hmul := ih.mul hF
    simpa [Nat.succ_mul, pow_succ] using hmul

/-- Over any semiring $R$, if $F, G : \mathcal{P}(\mathrm{Fin}\, d) \to R$ have boolean degrees at
most $1$ and $0$, then $(F(U) + G(U))^{m + 1} = F(U)^{m + 1} + H(U)$ for some $H$ of boolean degree
at most $m$. -/
lemma exists_isBoolPolyDegLe_of_pow_succ_add {R : Type*} [Semiring R] {d : ℕ}
    {F G : Finset (Fin d) → R} (hF : IsBoolPolyDegLe 1 F) (hG : IsBoolPolyDegLe 0 G) (m : ℕ) :
    ∃ H : Finset (Fin d) → R, IsBoolPolyDegLe m H ∧
      ∀ U : Finset (Fin d), (F U + G U) ^ (m + 1) = F U ^ (m + 1) + H U := by
  induction m with
  | zero => exact ⟨G, hG, fun U ↦ by simp⟩
  | succ m ih =>
    obtain ⟨H, hH, hFG⟩ := ih
    refine ⟨fun U ↦ F U ^ (m + 1) * G U + (H U * F U + H U * G U), ?_, fun U ↦ ?_⟩
    · have h1 : IsBoolPolyDegLe (m + 1) (fun U ↦ F U ^ (m + 1) * G U) := by
        simpa using (hF.pow (m + 1)).mul hG
      have h2 : IsBoolPolyDegLe (m + 1) (fun U ↦ H U * F U) := hH.mul hF
      have h3 : IsBoolPolyDegLe (m + 1) (fun U ↦ H U * G U) :=
        (hH.mul hG).mono (by omega)
      exact h1.add (h2.add h3)
    · rw [pow_succ (F U + G U) (m + 1), hFG U, pow_succ (F U) (m + 1)]
      simp only [add_mul, mul_add, add_assoc]
      abel

/-- The number of subsets $U \subseteq \mathrm{Fin}\, d$ containing $I$ equals $2^{|I^c|}$. -/
lemma card_filter_subset_eq_two_pow {d : ℕ} (I : Finset (Fin d)) :
    ((Finset.univ : Finset (Finset (Fin d))).filter (I ⊆ ·)).card = 2 ^ Iᶜ.card := by
  have hfilter : (Finset.univ : Finset (Finset (Fin d))).filter (I ⊆ ·) =
      Iᶜ.powerset.image (I ∪ ·) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    refine ⟨fun hIU ↦ ⟨U \ I, fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
      Finset.union_sdiff_of_subset hIU⟩, ?_⟩
    rintro ⟨W, _, rfl⟩
    exact Finset.subset_union_left
  have hinj : Set.InjOn (I ∪ ·) (Iᶜ.powerset : Set (Finset (Fin d))) := by
    intro W₁ hW₁ W₂ hW₂ heq
    have hsdiff : ∀ {W : Finset (Fin d)}, W ⊆ Iᶜ → (I ∪ W) \ I = W := fun {W} hW ↦ by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hxIW, hnxI⟩ ↦ hxIW.resolve_left hnxI,
        fun hxW ↦ ⟨Or.inr hxW, Finset.mem_compl.mp (hW hxW)⟩⟩
    dsimp only at heq
    rw [← hsdiff (Finset.mem_powerset.mp hW₁), heq, hsdiff (Finset.mem_powerset.mp hW₂)]
  rw [hfilter, Finset.card_image_of_injOn hinj, Finset.card_powerset]

/-- **Characteristic-$2$ boolean-cube vanishing**: in characteristic $2$, any boolean polynomial
$F : \mathcal{P}(\mathrm{Fin}\, d) \to D$ of degree $k < d$ has total sum
$\sum_{U \subseteq \mathrm{Fin}\, d} F(U) = 0$. -/
theorem IsBoolPolyDegLe.sum_eq_zero {D : Type*} [Semiring D] [CharP D 2] {d k : ℕ}
    {F : Finset (Fin d) → D} (hF : IsBoolPolyDegLe k F) (hkd : k < d) :
    ∑ U : Finset (Fin d), F U = 0 := by
  rcases hF with ⟨c, hc, hF⟩
  have hexp : ∀ U : Finset (Fin d), F U = ∑ I : Finset (Fin d), if I ⊆ U then c I else 0 :=
    fun U ↦ by
      rw [hF U, ← Finset.sum_filter]
      congr 1; ext I; simp [Finset.mem_powerset]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  by_cases hI : k < I.card
  · simp [hc I hI]
  · have hcompl_pos : 1 ≤ Iᶜ.card := by
      have htot := Finset.card_add_card_compl I
      rw [Fintype.card_fin] at htot
      omega
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_subset_eq_two_pow, nsmul_eq_mul]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hcompl_pos
    rw [hm, Nat.cast_pow, CharP.cast_eq_zero D 2, zero_pow (by omega), zero_mul]

end BoundedDegreeBooleanPolynomials

section BooleanCubePolarization

/-- Ordered left-to-right product $w_0 w_1 \cdots w_{m-1}$ of an $m$-tuple in a monoid. -/
@[expose]
def finWord {R : Type*} [Monoid R] : ∀ {m : ℕ}, (Fin m → R) → R
  | 0, _ => 1
  | _ + 1, w => finWord (Fin.init w) * w (Fin.last _)

/-- Evaluating `finWord` on an empty $0$-tuple yields $1$. -/
@[simp, grind =]
lemma finWord_zero {R : Type*} [Monoid R] (w : Fin 0 → R) : finWord w = 1 := rfl

/-- Evaluating `finWord` on an $(m + 1)$-tuple multiplies the `Fin.init` prefix product on the
right by the `Fin.last` entry. -/
@[simp, grind =]
lemma finWord_succ {R : Type*} [Monoid R] {m : ℕ} (w : Fin (m + 1) → R) :
    finWord w = finWord (Fin.init w) * w (Fin.last m) := rfl

/-- Over any monoid $R$, `finWord` of a `Fin.snoc` tuple multiplies the prefix `finWord` on the
right by $x$. -/
lemma finWord_snoc {R : Type*} [Monoid R] {m : ℕ} (w : Fin m → R) (x : R) :
    finWord (Fin.snoc w x) = finWord w * x := by
  simp [finWord_succ]

/-- Over any monoid $R$, `finWord` of the constant $m$-tuple $(x, \dots, x)$ equals $x^m$. -/
lemma finWord_const {R : Type*} [Monoid R] (x : R) (m : ℕ) :
    finWord (fun _ : Fin m ↦ x) = x ^ m := by
  induction m with
  | zero => simp
  | succ _ _ =>
    rw [finWord_succ, pow_succ]
    congr 1

/-- Over any semiring $R$ and finite index type $\iota$, the $m$-fold product
$\prod_{i < m} \sum_{r : \iota} b_{i,r}$ equals
$\sum_{f : \mathrm{Fin}\, m \to \iota} \prod_{i < m} b_{i, f(i)}$. -/
lemma finWord_sum_eq_sum_pi {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] {m : ℕ}
    (b : Fin m → ι → R) :
    finWord (fun i : Fin m ↦ ∑ r : ι, b i r) = ∑ f : Fin m → ι, finWord (fun i ↦ b i (f i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finWord_succ]
    have hinit : Fin.init (fun i : Fin (m + 1) ↦ ∑ r : ι, b i r) =
        fun i : Fin m ↦ ∑ r : ι, b i.castSucc r := rfl
    rw [hinit, ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_equiv (Equiv.prodComm (Fin m → ι) ι |>.trans (Fin.snocEquiv fun _ ↦ ι))
      (fun _ ↦ by simp) fun p _ ↦ ?_
    simp only [finWord_succ, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply]
    congr 1
    · congr 1; ext i; simp [Fin.init_def]
    · simp

/-- Over any monoid with zero $R$, `finWord` of conditionally zeroed entries equals the unmasked
word when all conditions hold and $0$ otherwise. -/
lemma finWord_ite {R : Type*} [MonoidWithZero R] {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (w : Fin m → R) :
    finWord (fun i : Fin m ↦ if P i then w i else 0) =
      if (∀ i : Fin m, P i) then finWord w else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finWord_succ]
    have hinit : Fin.init (fun i : Fin (m + 1) ↦ if P i then w i else 0) =
        fun i : Fin m ↦ if P i.castSucc then w i.castSucc else 0 := rfl
    rw [hinit, ih (fun i : Fin m ↦ P i.castSucc) (fun i : Fin m ↦ w i.castSucc)]
    have hw : finWord w = finWord (fun i : Fin m ↦ w i.castSucc) * w (Fin.last m) := rfl
    rw [hw]
    by_cases hall : ∀ i : Fin (m + 1), P i
    · simp [hall]
    · have hnall' := mt (Fin.forall_fin_succ' (P := P)).mpr hall
      by_cases h1 : ∀ i : Fin m, P i.castSucc
      · have h2 : ¬ P (Fin.last m) := fun hlast ↦ hnall' ⟨h1, hlast⟩
        simp [hall, h1, h2]
      · simp [hall, h1]

/-- **Multilinear boolean-cube polarization**: in characteristic $2$, summing the $m$-fold product
$\prod_{i < m} \bigl(\sum_{r \in U} a_{i, r}\bigr)$ over all $U \subseteq \mathrm{Fin}\, m$ isolates
the symmetric sum $\sum_{\sigma \in S_m} a_{0, \sigma(0)} \cdots a_{m-1, \sigma(m-1)}$. -/
theorem sum_bool_cube_finWord_eq_sum_perm {D : Type*} [Semiring D] [CharP D 2] {m : ℕ}
    (a : Fin m → Fin m → D) :
    ∑ U : Finset (Fin m), finWord (fun i : Fin m ↦ ∑ r ∈ U, a i r) =
      ∑ σ : Equiv.Perm (Fin m), finWord (fun i : Fin m ↦ a i (σ i)) := by
  have hexp : ∀ U : Finset (Fin m), finWord (fun i : Fin m ↦ ∑ r ∈ U, a i r) =
      ∑ f : Fin m → Fin m, if Finset.univ.image f ⊆ U then finWord (fun i ↦ a i (f i)) else 0 :=
    fun U ↦ by
      have hU : (fun i : Fin m ↦ ∑ r ∈ U, a i r) =
          fun i : Fin m ↦ ∑ r : Fin m, if r ∈ U then a i r else 0 := by
        ext i; rw [← Finset.sum_filter]; congr 1; ext r; simp
      rw [hU, finWord_sum_eq_sum_pi]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [finWord_ite (fun i ↦ f i ∈ U) (fun i ↦ a i (f i))]
      have hiff : (∀ i : Fin m, f i ∈ U) ↔ Finset.univ.image f ⊆ U := by
        simp [Finset.image_subset_iff]
      simp [hiff]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hbij_filter : ∑ f : Fin m → Fin m,
      (∑ U : Finset (Fin m),
        if Finset.univ.image f ⊆ U then finWord (fun i ↦ a i (f i)) else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin m ↦ Function.Bijective f),
        finWord (fun i ↦ a i (f i)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : Function.Bijective f
    · have himg : Finset.univ.image f = Finset.univ :=
        Finset.eq_univ_of_forall fun y ↦
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (hf.2 y).choose_spec⟩
      simp only [hf, ↓reduceIte, himg, Finset.univ_subset_iff]
      simp
    · simp only [hf, ↓reduceIte]
      have hne_univ : (Finset.univ : Finset (Fin m)).image f ≠ Finset.univ := fun heq ↦
        hf ((Finite.injective_iff_surjective.mpr fun y ↦ by
          obtain ⟨x, _, hxy⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ y)
          exact ⟨x, hxy⟩).bijective_of_finite)
      have hcard_lt : ((Finset.univ : Finset (Fin m)).image f).card < m := by
        simpa using Finset.card_lt_card
          (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne_univ⟩)
      refine IsBoolPolyDegLe.sum_eq_zero (k := (Finset.univ.image f).card) ?_ hcard_lt
      refine ⟨fun I ↦ if I = Finset.univ.image f then finWord (fun i ↦ a i (f i)) else 0,
        fun I hI ↦ ?_, fun U ↦ ?_⟩
      · have hne : I ≠ Finset.univ.image f := fun h0 ↦ by subst h0; omega
        simp [hne]
      · dsimp only; rw [Finset.sum_ite_eq']; simp [Finset.mem_powerset]
  rw [hbij_filter]
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _ ↦ (σ : Fin m → Fin m)) ?_ ?_ ?_ ?_ |>.symm
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ h; exact DFunLike.coe_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- In a characteristic-$2$ semiring $D$, the square of a finite sum $\sum_{p \in U} u_p$ of
pairwise commuting elements equals $\sum_{p \in U} u_p^2$. -/
lemma sum_sq_of_commute {D : Type*} [Semiring D] [CharP D 2] {ι : Type*} {u : ι → D}
    (hu : ∀ p q : ι, Commute (u p) (u q)) (U : Finset ι) :
    (∑ p ∈ U, u p) ^ 2 = ∑ p ∈ U, (u p) ^ 2 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, ← ih]
    have hcomm : Commute (u p) (∑ q ∈ s, u q) := Commute.sum_right _ _ _ fun q _ ↦ hu p q
    have hexp : (u p + ∑ q ∈ s, u q) ^ 2 =
        (u p) ^ 2 + (u p * ∑ q ∈ s, u q + (∑ q ∈ s, u q) * u p) + (∑ q ∈ s, u q) ^ 2 := by
      simp only [sq, add_mul, mul_add, add_assoc]; abel
    rw [hexp, ← hcomm.eq, CharTwo.add_self_eq_zero, add_zero]

/-- In characteristic $2$, for pairwise commuting $u_p$ and fixed $y \in D$, the map
$U \mapsto (u_U + y)^2$ has boolean degree $\le 1$. -/
lemma isBoolPolyDegLe_one_add_sq_of_commute {D : Type*} [Semiring D] [CharP D 2] {m : ℕ}
    {u : Fin m → D} (hu : ∀ p q : Fin m, Commute (u p) (u q)) (y : D) :
    IsBoolPolyDegLe 1 (fun U : Finset (Fin m) ↦ ((∑ p ∈ U, u p) + y) ^ 2) := by
  have h1 : IsBoolPolyDegLe 1 (fun U : Finset (Fin m) ↦
      (∑ p ∈ U, ((u p) ^ 2 + (u p * y + y * u p))) + y ^ 2) :=
    (IsBoolPolyDegLe.linear le_rfl _).add ((IsBoolPolyDegLe.const (y ^ 2)).mono (by decide))
  refine h1.congr fun U ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sum_sq_of_commute hu U,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [sq, add_mul, mul_add, add_assoc]; abel

/-- In characteristic $2$, for $m \ge 2$, $\varphi : D \to+ D$, and pairwise commuting $u_p$, the
double boolean-cube sum of $\varphi((u_U + x_V)^2)$ vanishes. -/
lemma sum_bool_cube_apply_sq_eq_zero {D : Type*} [Semiring D] [CharP D 2] {m r : ℕ} (hm : 2 ≤ m)
    (φ : D →+ D) {u : Fin m → D} (hu : ∀ p q : Fin m, Commute (u p) (u q)) (x : Fin r → D) :
    ∑ U : Finset (Fin m), ∑ V : Finset (Fin r),
      φ (((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun V _ ↦
    ((isBoolPolyDegLe_one_add_sq_of_commute hu _).comp_addMonoidHom φ).sum_eq_zero (by omega)

/-- For $2 \le m$, $1 \le r$, and $\varphi : D \to+ D$, summing $(u_U + x_V) \varphi(u_U + x_V)$
over $\mathcal{P}(\mathrm{Fin}\, m) \times \mathcal{P}(\mathrm{Fin}\, r)$ vanishes in
characteristic $2$. -/
lemma sum_bool_cube_mul_apply_eq_zero {D : Type*} [Semiring D] [CharP D 2] {m r : ℕ} (hm : 2 ≤ m)
    (hr : 1 ≤ r) (φ : D →+ D) (u : Fin m → D) (x : Fin r → D) :
    ∑ U : Finset (Fin m), ∑ V : Finset (Fin r),
      ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) * φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) = 0 := by
  have hexp : ∀ (U : Finset (Fin m)) (V : Finset (Fin r)),
      ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) * φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) =
        ((∑ p ∈ U, u p) * φ (∑ p ∈ U, u p)) +
          (((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) * φ (∑ q ∈ V, x q) +
            (∑ q ∈ V, x q) * φ (∑ p ∈ U, u p)) := fun U V ↦ by
    simp only [map_add, add_mul, mul_add, add_assoc]
    abel
  simp_rw [hexp]
  have hdist : ∑ U : Finset (Fin m), ∑ V : Finset (Fin r),
      (((∑ p ∈ U, u p) * φ (∑ p ∈ U, u p)) +
        (((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) * φ (∑ q ∈ V, x q) +
          (∑ q ∈ V, x q) * φ (∑ p ∈ U, u p))) =
      (∑ U : Finset (Fin m), ∑ _ : Finset (Fin r), (∑ p ∈ U, u p) * φ (∑ p ∈ U, u p)) +
      (∑ U : Finset (Fin m), ∑ V : Finset (Fin r),
        (((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) * φ (∑ q ∈ V, x q) +
          (∑ q ∈ V, x q) * φ (∑ p ∈ U, u p))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun U _ ↦ Finset.sum_add_distrib
  rw [hdist]
  have hA : ∑ U : Finset (Fin m), ∑ _ : Finset (Fin r),
      (∑ p ∈ U, u p) * φ (∑ p ∈ U, u p) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ (IsBoolPolyDegLe.const _).sum_eq_zero hr
  have hB : ∑ U : Finset (Fin m), ∑ V : Finset (Fin r),
      (((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) * φ (∑ q ∈ V, x q) +
        (∑ q ∈ V, x q) * φ (∑ p ∈ U, u p)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun V _ ↦ ?_
    have hlinU : IsBoolPolyDegLe 1 (fun U : Finset (Fin m) ↦ ∑ p ∈ U, u p) :=
      IsBoolPolyDegLe.linear le_rfl u
    have hdeg1 : IsBoolPolyDegLe 1 (fun U : Finset (Fin m) ↦
        ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) * φ (∑ q ∈ V, x q)) := by
      simpa using (hlinU.add ((IsBoolPolyDegLe.const _).mono (by decide))).mul
        (IsBoolPolyDegLe.const _)
    have hdeg2 : IsBoolPolyDegLe 1 (fun U : Finset (Fin m) ↦
        (∑ q ∈ V, x q) * φ (∑ p ∈ U, u p)) := by
      simpa using (IsBoolPolyDegLe.const _).mul (hlinU.comp_addMonoidHom φ)
    exact (hdeg1.add hdeg2).sum_eq_zero (by omega)
  rw [hA, hB, add_zero]

/-- In characteristic $2$, for $2 \le m$, $2^{i - 1} + 1 < m$ when $i \ge 1$ (and $1 \le r$ when
$i = 0$), $\varphi : D \to+ D$, and pairwise commuting $u_p$, summing
$(u_U + x_V)^{2^i} \varphi(u_U + x_V)$ over
$\mathcal{P}(\mathrm{Fin}\, m) \times \mathcal{P}(\mathrm{Fin}\, r)$ yields $0$. -/
lemma sum_bool_cube_pow_two_pow_mul_eq_zero {D : Type*} [Semiring D] [CharP D 2] {m r i : ℕ}
    (hm : 2 ≤ m) (hdeg : 1 ≤ i → 2 ^ (i - 1) + 1 < m) (hr : i = 0 → 1 ≤ r) (φ : D →+ D)
    {u : Fin m → D} (hu : ∀ p q : Fin m, Commute (u p) (u q)) (x : Fin r → D) :
    ∑ U : Finset (Fin m), ∑ V : Finset (Fin r),
      ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2 ^ i * φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) = 0 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simpa using sum_bool_cube_mul_apply_eq_zero hm (hr rfl) φ u x
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun V _ ↦ ?_
    let a' := 2 ^ (i - 1)
    have ha'_lt : a' + 1 < m := hdeg (Nat.pos_of_ne_zero hi0)
    have hpow_eq : 2 ^ i = 2 * a' := by
      dsimp only [a']
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hi0), pow_succ']
      rfl
    have hpow_deg : IsBoolPolyDegLe a' (fun U : Finset (Fin m) ↦
        ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2 ^ i) := by
      simpa [hpow_eq, pow_mul] using
        (isBoolPolyDegLe_one_add_sq_of_commute hu (∑ q ∈ V, x q)).pow a'
    have hphi_deg : IsBoolPolyDegLe 1 (fun U : Finset (Fin m) ↦
        φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q))) :=
      ((IsBoolPolyDegLe.linear le_rfl u).add
        ((IsBoolPolyDegLe.const _).mono (by decide))).comp_addMonoidHom φ
    exact (hpow_deg.mul hphi_deg).sum_eq_zero ha'_lt

/-- In a characteristic-$2$ semiring $D$, for $1 \le r < n$, pairwise commuting $u_p$
($p < n$), $y \in D$, and $\varphi : D \to+ D$, summing $(u_U + y)^{2r} \varphi(u_U + y)$ over
$U \subseteq \mathrm{Fin}\, n$ equals summing
$\bigl(\sum_{p \in U} u_p^2 + (u_U y + y u_U)\bigr)^r \varphi(u_U)$. -/
lemma sum_bool_cube_pow_two_mul_eq_sum_sq_add_commutator {D : Type*} [Semiring D] [CharP D 2]
    {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) (φ : D →+ D) {u : Fin n → D}
    (hu : ∀ p q : Fin n, Commute (u p) (u q)) (y : D) :
    ∑ U : Finset (Fin n),
      ((∑ p ∈ U, u p) + y) ^ (2 * r) * φ ((∑ p ∈ U, u p) + y) =
    ∑ U : Finset (Fin n),
      ((∑ p ∈ U, (u p) ^ 2) + ((∑ p ∈ U, u p) * y + y * (∑ p ∈ U, u p))) ^ r *
        φ (∑ p ∈ U, u p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr1)
  let AB : Finset (Fin n) → D := fun U ↦
    (∑ p ∈ U, (u p) ^ 2) + ((∑ p ∈ U, u p) * y + y * (∑ p ∈ U, u p))
  have hAB : IsBoolPolyDegLe 1 AB := by
    refine ((IsBoolPolyDegLe.linear le_rfl (fun p ↦ (u p) ^ 2)).add
      (IsBoolPolyDegLe.linear le_rfl (fun p ↦ u p * y + y * u p))).congr fun U ↦ ?_
    dsimp only [AB]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  obtain ⟨H₁, hH₁, hpow₁⟩ := exists_isBoolPolyDegLe_of_pow_succ_add hAB
    (IsBoolPolyDegLe.const (y ^ 2)) m
  have hsplit : ∀ U : Finset (Fin n),
      ((∑ p ∈ U, u p) + y) ^ (2 * (m + 1)) * φ ((∑ p ∈ U, u p) + y) =
        AB U ^ (m + 1) * φ (∑ p ∈ U, u p) +
          ((AB U + y ^ 2) ^ (m + 1) * φ y + H₁ U * φ (∑ p ∈ U, u p)) := fun U ↦ by
    have hsq : ((∑ p ∈ U, u p) + y) ^ 2 = AB U + y ^ 2 := by
      dsimp only [AB]
      rw [← sum_sq_of_commute hu U]
      simp only [sq, add_mul, mul_add, add_assoc]; abel
    rw [pow_mul, hsq, map_add, mul_add, hpow₁ U]
    simp only [add_mul, add_assoc]; abel
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hrem0 : ∑ U : Finset (Fin n),
      ((AB U + y ^ 2) ^ (m + 1) * φ y + H₁ U * φ (∑ p ∈ U, u p)) = 0 := by
    have hd1 : IsBoolPolyDegLe (m + 1) (fun U ↦ (AB U + y ^ 2) ^ (m + 1) * φ y) := by
      simpa using ((hAB.add ((IsBoolPolyDegLe.const _).mono (by decide))).pow (m + 1)).mul
        (IsBoolPolyDegLe.const _)
    have hd2 : IsBoolPolyDegLe (m + 1) (fun U ↦ H₁ U * φ (∑ p ∈ U, u p)) :=
      hH₁.mul ((IsBoolPolyDegLe.linear le_rfl u).comp_addMonoidHom φ)
    exact (hd1.add hd2).sum_eq_zero hrn
  rw [hrem0, add_zero]

/-- In characteristic $2$, for $d < m$, $\varphi : D \to+ D$, and pairwise commuting $u_p$, summing
$(u_U + x_V)^{2 d} \varphi(u_U + x_V)$ over
$\mathcal{P}(\mathrm{Fin}\, m) \times \mathcal{P}(\mathrm{Fin}\, d)$ reduces to summing
$(u_U x_V + x_V u_U)^d \varphi(u_U)$. -/
lemma sum_bool_cube_pow_two_mul_eq_sum_commutator_pow {D : Type*} [Semiring D] [CharP D 2]
    {m d : ℕ} (hdm : d < m) (φ : D →+ D) {u : Fin m → D}
    (hu : ∀ p q : Fin m, Commute (u p) (u q)) (x : Fin d → D) :
    ∑ U : Finset (Fin m), ∑ V : Finset (Fin d),
      ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ (2 * d) * φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) =
    ∑ U : Finset (Fin m), ∑ V : Finset (Fin d),
      ((∑ p ∈ U, u p) * (∑ q ∈ V, x q) + (∑ q ∈ V, x q) * (∑ p ∈ U, u p)) ^ d *
        φ (∑ p ∈ U, u p) := by
  rcases d with _ | r
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
    simp [Finset.eq_empty_of_isEmpty V]
  rw [Finset.sum_comm]
  simp_rw [sum_bool_cube_pow_two_mul_eq_sum_sq_add_commutator (Nat.succ_pos r) hdm φ hu]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  let B : Finset (Fin (r + 1)) → D := fun V ↦
    (∑ p ∈ U, u p) * (∑ q ∈ V, x q) + (∑ q ∈ V, x q) * (∑ p ∈ U, u p)
  have hBV : IsBoolPolyDegLe 1 B := by
    refine (IsBoolPolyDegLe.linear le_rfl
      (fun q ↦ (∑ p ∈ U, u p) * x q + x q * (∑ p ∈ U, u p))).congr fun V ↦ ?_
    dsimp only [B]; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  obtain ⟨H₂, hH₂, hpow₂⟩ := exists_isBoolPolyDegLe_of_pow_succ_add hBV
    (IsBoolPolyDegLe.const (∑ p ∈ U, (u p) ^ 2)) r
  have hsplit₂ : ∀ V : Finset (Fin (r + 1)),
      ((∑ p ∈ U, (u p) ^ 2) + B V) ^ (r + 1) * φ (∑ p ∈ U, u p) =
        B V ^ (r + 1) * φ (∑ p ∈ U, u p) + H₂ V * φ (∑ p ∈ U, u p) := fun V ↦ by
    rw [add_comm _ (B V), hpow₂ V, add_mul]
  rw [Finset.sum_congr rfl fun V _ ↦ hsplit₂ V, Finset.sum_add_distrib]
  have hrem₂ : ∑ V : Finset (Fin (r + 1)), H₂ V * φ (∑ p ∈ U, u p) = 0 :=
    (hH₂.mul (IsBoolPolyDegLe.const _)).sum_eq_zero (Nat.lt_succ_self r)
  rw [hrem₂, add_zero]

/-- In characteristic $2$, for $\varphi : D \to+ D$, polarizing
$(u_U x_V + x_V u_U)^d \varphi(u_U)$ over
$\mathcal{P}(\mathrm{Fin}\,(d + 1)) \times \mathcal{P}(\mathrm{Fin}\, d)$ yields the symmetric
sum over $(\sigma, \tau) \in S_{d+1} \times S_d$. -/
lemma sum_bool_cube_commutator_pow_eq_sum_perm {D : Type*} [Semiring D] [CharP D 2] {d : ℕ}
    (φ : D →+ D) (u : Fin (d + 1) → D) (x : Fin d → D) :
    ∑ U : Finset (Fin (d + 1)), ∑ V : Finset (Fin d),
      ((∑ p ∈ U, u p) * (∑ q ∈ V, x q) + (∑ q ∈ V, x q) * (∑ p ∈ U, u p)) ^ d *
        φ (∑ p ∈ U, u p) =
    ∑ σ : Equiv.Perm (Fin (d + 1)), ∑ τ : Equiv.Perm (Fin d),
      finWord (fun s : Fin d ↦ u (σ s.castSucc) * x (τ s) + x (τ s) * u (σ s.castSucc)) *
        φ (u (σ (Fin.last d))) := by
  have hV_pol : ∀ U : Finset (Fin (d + 1)),
      ∑ V : Finset (Fin d),
        ((∑ p ∈ U, u p) * (∑ q ∈ V, x q) + (∑ q ∈ V, x q) * (∑ p ∈ U, u p)) ^ d *
          φ (∑ p ∈ U, u p) =
      ∑ τ : Equiv.Perm (Fin d),
        finWord (fun s : Fin d ↦
          ∑ p ∈ U, (u p * x (τ s) + x (τ s) * u p)) * φ (∑ p ∈ U, u p) := fun U ↦ by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have hrew : ∀ V : Finset (Fin d),
        ((∑ p ∈ U, u p) * (∑ q ∈ V, x q) + (∑ q ∈ V, x q) * (∑ p ∈ U, u p)) ^ d =
          finWord (fun _ : Fin d ↦
            ∑ q ∈ V, ∑ p ∈ U, (u p * x q + x q * u p)) := fun V ↦ by
      rw [← finWord_const _ d]
      congr 1; ext _
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hrew]
    exact sum_bool_cube_finWord_eq_sum_perm _
  simp_rw [hV_pol]
  rw [Finset.sum_comm]
  have hU_pol : ∀ τ : Equiv.Perm (Fin d),
      ∑ U : Finset (Fin (d + 1)),
        finWord (fun s : Fin d ↦ ∑ p ∈ U, (u p * x (τ s) + x (τ s) * u p)) * φ (∑ p ∈ U, u p) =
      ∑ σ : Equiv.Perm (Fin (d + 1)),
        finWord (fun s : Fin d ↦ u (σ s.castSucc) * x (τ s) + x (τ s) * u (σ s.castSucc)) *
          φ (u (σ (Fin.last d))) := fun τ ↦ by
    let M : Fin (d + 1) → Fin (d + 1) → D :=
      Fin.snoc (fun s : Fin d ↦ fun p ↦ u p * x (τ s) + x (τ s) * u p) (fun p ↦ φ (u p))
    have hM_lhs : ∀ U : Finset (Fin (d + 1)),
        finWord (fun s : Fin d ↦ ∑ p ∈ U, (u p * x (τ s) + x (τ s) * u p)) * φ (∑ p ∈ U, u p) =
        finWord (fun s : Fin (d + 1) ↦ ∑ p ∈ U, M s p) := fun U ↦ by
      rw [map_sum, ← finWord_snoc]; congr 1; ext s; refine Fin.lastCases ?_ ?_ s <;> simp [M]
    have hM_rhs : ∀ σ : Equiv.Perm (Fin (d + 1)), finWord (fun s : Fin (d + 1) ↦ M s (σ s)) =
        finWord (fun s : Fin d ↦ u (σ s.castSucc) * x (τ s) + x (τ s) * u (σ s.castSucc)) *
          φ (u (σ (Fin.last d))) := fun σ ↦ by
      rw [← finWord_snoc]; congr 1; ext s; refine Fin.lastCases ?_ ?_ s <;> simp [M]
    simp_rw [hM_lhs, sum_bool_cube_finWord_eq_sum_perm M, hM_rhs]
  simp_rw [hU_pol]
  exact Finset.sum_comm

/-- **Boolean-cube power polarization**: in characteristic $2$, for $d \in \mathbb{N}$,
$\varphi : D \to+ D$, pairwise commuting $u : \mathrm{Fin}\,(d + 1) \to D$, and
$x : \mathrm{Fin}\, d \to D$, summing $(u_U + x_V)^{2d} \varphi(u_U + x_V)$ over
$\mathcal{P}(\mathrm{Fin}\,(d + 1)) \times \mathcal{P}(\mathrm{Fin}\, d)$ equals the symmetric
anticommutator sum over $S_{d+1} \times S_d$. -/
theorem sum_bool_cube_pow_two_mul_eq_sum_perm {D : Type*} [Semiring D] [CharP D 2] {d : ℕ}
    (φ : D →+ D) {u : Fin (d + 1) → D} (hu : ∀ p q : Fin (d + 1), Commute (u p) (u q))
    (x : Fin d → D) :
    ∑ U : Finset (Fin (d + 1)), ∑ V : Finset (Fin d),
      ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ (2 * d) * φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) =
    ∑ σ : Equiv.Perm (Fin (d + 1)), ∑ τ : Equiv.Perm (Fin d),
      finWord (fun s : Fin d ↦ u (σ s.castSucc) * x (τ s) + x (τ s) * u (σ s.castSucc)) *
        φ (u (σ (Fin.last d))) := by
  rw [sum_bool_cube_pow_two_mul_eq_sum_commutator_pow (Nat.lt_succ_self d) φ hu x]
  exact sum_bool_cube_commutator_pow_eq_sum_perm φ u x

/-- **Polarized annihilation for lower-degree $2$-power sums**: if $D$ is a semiring of
characteristic $2$, $d \ge 1$, $S \subseteq \mathbb{N}$ is a finite set of exponents satisfying
$2^{i-1} < d$ whenever $i \in S$ and $i \ge 1$, and $\varphi : D \to+ D$ satisfies
$\varphi(z^2) = \bigl(\sum_{i \in S} z^{2^i} + z^{2 d}\bigr) \varphi(z)$, then for pairwise
commuting $u : \mathrm{Fin}\,(d + 1) \to D$ and arbitrary $x : \mathrm{Fin}\, d \to D$,
$\sum_{\sigma \in S_{d+1}} \sum_{\tau \in S_d} [u_{\sigma(0)}, x_{\tau(0)}] \cdots
[u_{\sigma(d-1)}, x_{\tau(d-1)}] \varphi(u_{\sigma(d)}) = 0$. -/
theorem sum_perm_derivation_eq_zero_of_apply_sq_eq_sum {D : Type*} [Semiring D]
    [CharP D 2] {d : ℕ} (hd : 1 ≤ d) {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i → 2 ^ (i - 1) < d)
    {φ : D →+ D} (hsq : ∀ z : D, φ (z ^ 2) = ((∑ i ∈ S, z ^ 2 ^ i) + z ^ (2 * d)) * φ z)
    {u : Fin (d + 1) → D} (hu : ∀ p q : Fin (d + 1), Commute (u p) (u q)) (x : Fin d → D) :
    ∑ σ : Equiv.Perm (Fin (d + 1)), ∑ τ : Equiv.Perm (Fin d),
      finWord (fun s : Fin d ↦ u (σ s.castSucc) * x (τ s) + x (τ s) * u (σ s.castSucc)) *
        φ (u (σ (Fin.last d))) = 0 := by
  have hlhs : ∑ U : Finset (Fin (d + 1)), ∑ V : Finset (Fin d),
      φ (((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2) = 0 :=
    sum_bool_cube_apply_sq_eq_zero (Nat.succ_le_succ hd) φ hu x
  simp_rw [hsq, add_mul, Finset.sum_mul] at hlhs
  have hswap : ∀ U : Finset (Fin (d + 1)),
      (∑ V : Finset (Fin d), ∑ i ∈ S,
        ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2 ^ i * φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q))) =
      ∑ i ∈ S, ∑ V : Finset (Fin d),
        ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2 ^ i * φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) :=
    fun U ↦ Finset.sum_comm
  have hsplit_lhs : ∑ U : Finset (Fin (d + 1)), ∑ V : Finset (Fin d),
      ((∑ i ∈ S, ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2 ^ i *
          φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q))) +
        ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ (2 * d) *
          φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q))) =
      (∑ i ∈ S, ∑ U : Finset (Fin (d + 1)), ∑ V : Finset (Fin d),
        ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2 ^ i *
          φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q))) +
      (∑ U : Finset (Fin (d + 1)), ∑ V : Finset (Fin d),
        ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ (2 * d) *
          φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q))) := by
    simp_rw [Finset.sum_add_distrib, hswap]
    congr 1
    exact Finset.sum_comm
  rw [hsplit_lhs] at hlhs
  have hlow : ∑ i ∈ S, ∑ U : Finset (Fin (d + 1)), ∑ V : Finset (Fin d),
      ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) ^ 2 ^ i *
        φ ((∑ p ∈ U, u p) + (∑ q ∈ V, x q)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      sum_bool_cube_pow_two_pow_mul_eq_zero (Nat.succ_le_succ hd)
        (fun hi1 ↦ Nat.succ_lt_succ (hS i hi hi1)) (fun _ ↦ hd) φ hu x
  rwa [hlow, zero_add, sum_bool_cube_pow_two_mul_eq_sum_perm φ hu x] at hlhs

end BooleanCubePolarization

section FrobeniusSumSpecialization

/-- **Two-term Frobenius-sum derivation polarization**: if $D$ is a semiring of characteristic
$2$, $i < k$, $d = 2^{k - 1}$, $\varphi : D \to+ D$ satisfies
$\varphi(z^2) = (z^{2^i} + z^{2^k}) \varphi(z)$, and $u : \mathrm{Fin}\,(d + 1) \to D$ consists of
pairwise commuting elements, then
$\sum_{\sigma \in S_{d+1}} \sum_{\tau \in S_d} [u_{\sigma(0)}, x_{\tau(0)}] \cdots
[u_{\sigma(d-1)}, x_{\tau(d-1)}] \varphi(u_{\sigma(d)}) = 0$ for $x : \mathrm{Fin}\, d \to D$. -/
theorem sum_perm_derivation_eq_zero_of_apply_sq {D : Type*} [Semiring D] [CharP D 2] {i k : ℕ}
    (hik : i < k) {φ : D →+ D} (hsq : ∀ z : D, φ (z ^ 2) = (z ^ 2 ^ i + z ^ 2 ^ k) * φ z)
    {u : Fin (2 ^ (k - 1) + 1) → D} (hu : ∀ p q : Fin (2 ^ (k - 1) + 1), Commute (u p) (u q))
    (x : Fin (2 ^ (k - 1)) → D) :
    ∑ σ : Equiv.Perm (Fin (2 ^ (k - 1) + 1)), ∑ τ : Equiv.Perm (Fin (2 ^ (k - 1))),
      finWord (fun s : Fin (2 ^ (k - 1)) ↦
        u (σ s.castSucc) * x (τ s) + x (τ s) * u (σ s.castSucc)) *
          φ (u (σ (Fin.last (2 ^ (k - 1))))) = 0 := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < k), pow_succ']
    rfl
  refine sum_perm_derivation_eq_zero_of_apply_sq_eq_sum
    (d := 2 ^ (k - 1)) Nat.one_le_two_pow (S := {i}) (fun j hj hj1 ↦ ?_)
    (fun z ↦ by simpa [h2k] using hsq z) hu x
  rw [Finset.mem_singleton] at hj
  subst hj
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

end FrobeniusSumSpecialization

section BooleanPolarizationWitnesses

/-- Over `ZMod 2`, the subset-cardinality parity map $U \mapsto \sum_{r \in U} 1$ on subsets of
`Fin 2` is a boolean polynomial of degree at most $1$. -/
theorem isBoolPolyDegLe_one_sum_zmod_two :
    IsBoolPolyDegLe 1 (fun U : Finset (Fin 2) ↦ ∑ _ ∈ U, (1 : ZMod 2)) :=
  IsBoolPolyDegLe.linear le_rfl _

/-- Over `ZMod 2`, summing the subset-cardinality parity map $U \mapsto \sum_{r \in U} 1$ over all
subsets $U$ of `Fin 2` yields $0$. -/
theorem sum_bool_cube_linear_zmod_two :
    ∑ U : Finset (Fin 2), (∑ _ ∈ U, (1 : ZMod 2)) = 0 :=
  isBoolPolyDegLe_one_sum_zmod_two.sum_eq_zero (by decide)

/-- Over `ZMod 2`, the top-monomial indicator sending `Finset.univ` on `Fin 2` to $1$ and all
proper subsets to $0$ is not a boolean polynomial of degree at most $1$. -/
theorem not_isBoolPolyDegLe_one_indicator_univ_zmod_two :
    ¬ IsBoolPolyDegLe 1
      (fun U : Finset (Fin 2) ↦ if U = Finset.univ then (1 : ZMod 2) else 0) := by
  intro h1
  have h0 := h1.sum_eq_zero (by decide)
  simp at h0

end BooleanPolarizationWitnesses

end PaperLib.Algebra.BooleanPolarization
