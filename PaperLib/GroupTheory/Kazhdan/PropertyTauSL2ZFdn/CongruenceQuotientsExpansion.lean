module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.CongruenceQuotientsExpansion

open scoped BigOperators MatrixGroups

universe u

/-!
# Congruence Subgroups of `SL(2, ℤ)` and Property `(τ)` Equivalence

This module develops:
1. Principal congruence subgroups `Γ(N) ≤ SL(2, ℤ)` and strong approximation
   (surjectivity of `SL(2, ℤ) → SL(2, ZMod N)`).
2. Discrete Laplacians, Dirichlet energy, edge expansion, and the discrete Cheeger
   inequality on finite Cayley and Schreier graphs.
3. The equivalence between Kazhdan constants and spectral gaps on finite groups.
4. The equivalence between Property `(τ)`, uniform Kazhdan constants, uniform
   discrete Laplacian spectral gaps, and uniform edge expansion across families of
   finite-index normal subgroups, specialized to `{Γ(N) : N ≥ 1}` in `SL(2, ℤ)`.
-/

/-! ### Section 1: Principal Congruence Subgroups and Strong Approximation -/

/-- The reduction-modulo-`N` group homomorphism `SL(2, ℤ) →* SL(2, ZMod N)`. -/
def modReduction (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- The principal congruence subgroup `Γ(N) = ker(SL(2, ℤ) → SL(2, ZMod N))`. -/
def principalCongruence (N : ℕ) : Subgroup SL(2, ℤ) :=
  (modReduction N).ker

/-- Every principal congruence subgroup `Γ(N)` is normal in `SL(2, ℤ)`. -/
instance principalCongruence_normal (N : ℕ) : (principalCongruence N).Normal :=
  MonoidHom.normal_ker (modReduction N)

/-- Entrywise characterization of membership in `Γ(N)`. -/
lemma mem_principalCongruence_iff (N : ℕ) (g : SL(2, ℤ)) :
    g ∈ principalCongruence N ↔
      ∀ i j : Fin 2, (g.1 i j : ZMod N) = if i = j then 1 else 0 := by
  rw [principalCongruence, MonoidHom.mem_ker, modReduction]
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun (congr_arg Subtype.val h) i) j
    simpa [Matrix.one_apply] using hij
  · intro h
    ext i j
    simpa [Matrix.one_apply] using h i j

/-- Principal congruence subgroups are antitone under divisibility of the level. -/
lemma principalCongruence_antitone_dvd {M N : ℕ} (h : M ∣ N) :
    principalCongruence N ≤ principalCongruence M := by
  intro g hg
  rw [mem_principalCongruence_iff] at hg ⊢
  intro i j
  have h1 := congr_arg (ZMod.castHom h (ZMod M)) (hg i j)
  rw [map_intCast] at h1
  split_ifs at h1 ⊢
  · rw [map_one] at h1
    exact h1
  · rw [map_zero] at h1
    exact h1

/-- Elementary coprime row lifting: if `a, b ∈ ℤ` satisfy that no prime divides all of
`a, b, N` (with `N ≥ 1`), then there exist `a', b' ∈ ℤ` congruent to `a, b` modulo `N`
with `IsCoprime a' b'`. -/
private lemma exists_coprime_lift_mod {N : ℕ} (hN : 0 < N) (a b : ℤ)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → ¬ p ∣ N) :
    ∃ a' b' : ℤ, (a' : ZMod N) = (a : ZMod N) ∧ (b' : ZMod N) = (b : ZMod N) ∧
      IsCoprime a' b' := by
  let a' : ℤ := if a = 0 then (N : ℤ) else a
  have ha'_ne : a' ≠ 0 := by
    dsimp [a']
    split_ifs with ha
    · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    · exact ha
  have ha'_mod : (a' : ZMod N) = (a : ZMod N) := by
    dsimp [a']
    split_ifs with ha
    · simp [ha]
    · rfl
  have hcop' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a' → (p : ℤ) ∣ b → ¬ p ∣ N := by
    intro p hp hpa hpb
    dsimp [a'] at hpa
    split_ifs at hpa with ha
    · exact hcop p hp (by simp [ha]) hpb
    · exact hcop p hp hpa hpb
  let S : Finset ℕ := a'.natAbs.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ b)
  let k : ℕ := ∏ p ∈ S, p
  let b' : ℤ := b + (k : ℤ) * (N : ℤ)
  refine ⟨a', b', ha'_mod, ?_, ?_⟩
  · simp [b']
  · rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hpa : (p : ℤ) ∣ a' := (Int.natCast_dvd_natCast.mpr hpdvd).trans (Int.gcd_dvd_left a' b')
    have hpb' : (p : ℤ) ∣ b' := (Int.natCast_dvd_natCast.mpr hpdvd).trans (Int.gcd_dvd_right a' b')
    have hpa_nat : p ∣ a'.natAbs := Int.natCast_dvd.mp hpa
    have hp_mem : p ∈ a'.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpa_nat, Int.natAbs_ne_zero.mpr ha'_ne⟩
    by_cases hpb : (p : ℤ) ∣ b
    · have hpkN : (p : ℤ) ∣ ((k * N : ℕ) : ℤ) := by
        have h1 : (p : ℤ) ∣ (k : ℤ) * (N : ℤ) := (dvd_add_right hpb).mp hpb'
        simpa [Nat.cast_mul] using h1
      have hpkN_nat : p ∣ k * N := Int.natCast_dvd_natCast.mp hpkN
      rcases hp.dvd_mul.mp hpkN_nat with hpk | hpN
      · have hex : ∀ T : Finset ℕ, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := by
          intro T
          induction T using Finset.induction with
          | empty =>
            intro h
            simp only [Finset.prod_empty] at h
            exact absurd h hp.not_dvd_one
          | insert q T hqT ih =>
            intro h
            rw [Finset.prod_insert hqT] at h
            rcases hp.dvd_mul.mp h with hpq | hpT
            · exact ⟨q, Finset.mem_insert_self q T, hpq⟩
            · obtain ⟨r, hrT, hpr⟩ := ih hpT
              exact ⟨r, Finset.mem_insert_of_mem hrT, hpr⟩
        obtain ⟨q, hqS, hpq⟩ := hex S hpk
        have hq_mem : q ∈ a'.natAbs.primeFactors := (Finset.mem_filter.mp hqS).1
        have hq_ndvd : ¬ (q : ℤ) ∣ b := (Finset.mem_filter.mp hqS).2
        have hq : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
        exact hq_ndvd (heq ▸ hpb)
      · exact hcop' p hp hpa hpb hpN
    · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp_mem, hpb⟩
      have hpk : p ∣ k := Finset.dvd_prod_of_mem (fun q => q) hpS
      have hpkN : (p : ℤ) ∣ (k : ℤ) * (N : ℤ) :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpk) (N : ℤ)
      exact hpb ((dvd_add_left hpkN).mp hpb')

/-- Strong approximation for `SL(2, ℤ)`: the reduction homomorphism
`SL(2, ℤ) → SL(2, ZMod N)` is surjective for every `N : ℕ`. -/
theorem modReduction_surjective (N : ℕ) : Function.Surjective (modReduction N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro g
    refine ⟨g, ?_⟩
    ext i j
    change ((g.1 i j : ℤ) : ℤ) = g.1 i j
    exact Int.cast_id
  · intro g
    have : NeZero N := ⟨hN.ne'⟩
    set a : ℤ := ((g.1 0 0).val : ℤ)
    set b : ℤ := ((g.1 0 1).val : ℤ)
    set c0 : ℤ := ((g.1 1 0).val : ℤ)
    set d0 : ℤ := ((g.1 1 1).val : ℤ)
    have ha : (a : ZMod N) = g.1 0 0 := by simp [a]
    have hb : (b : ZMod N) = g.1 0 1 := by simp [b]
    have hc0 : (c0 : ZMod N) = g.1 1 0 := by simp [c0]
    have hd0 : (d0 : ZMod N) = g.1 1 1 := by simp [d0]
    have hdet_g : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.2
    have hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → ¬ p ∣ N := by
      intro p hp hpa hpb hpN
      have hmod : ((a * d0 - b * c0 - 1 : ℤ) : ZMod N) = 0 := by
        simp [ha, hb, hc0, hd0, hdet_g]
      have hNdvd : (N : ℤ) ∣ a * d0 - b * c0 - 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
      have hpdvd1 : (p : ℤ) ∣ a * d0 - b * c0 - 1 :=
        (Int.ofNat_dvd.mpr hpN).trans hNdvd
      have hpdvd2 : (p : ℤ) ∣ a * d0 - b * c0 :=
        dvd_sub (hpa.mul_right d0) (hpb.mul_right c0)
      have hpdvd_one : (p : ℤ) ∣ 1 := by
        have h1 : (1 : ℤ) = (a * d0 - b * c0) - (a * d0 - b * c0 - 1) := by ring
        rw [h1]
        exact dvd_sub hpdvd2 hpdvd1
      exact hp.not_dvd_one (Int.ofNat_dvd.mp hpdvd_one)
    obtain ⟨a', b', ha', hb', hcop'⟩ := exists_coprime_lift_mod hN a b hcop
    obtain ⟨x, y, hxy⟩ := hcop'
    have hmod' : ((a' * d0 - b' * c0 - 1 : ℤ) : ZMod N) = 0 := by
      simp [ha', hb', ha, hb, hc0, hd0, hdet_g]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod'
    set c' : ℤ := c0 + (N : ℤ) * k * y
    set d' : ℤ := d0 - (N : ℤ) * k * x
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![a', b'; c', d']
    have hdetM : M.det = 1 := by
      rw [Matrix.det_fin_two_of]
      dsimp only [c', d']
      linear_combination hk - (N : ℤ) * k * hxy
    refine ⟨⟨M, hdetM⟩, ?_⟩
    ext i j
    change (M i j : ZMod N) = g.1 i j
    fin_cases i <;> fin_cases j <;>
      simp [M, c', d', ha', hb', ha, hb, hc0, hd0]

/-- The canonical isomorphism `SL(2, ℤ) ⧸ Γ(N) ≃* SL(2, ZMod N)`. -/
noncomputable def congruenceQuotientEquiv (N : ℕ) :
    SL(2, ℤ) ⧸ principalCongruence N ≃* SL(2, ZMod N) :=
  QuotientGroup.quotientKerEquivOfSurjective (modReduction N) (modReduction_surjective N)

/-- For every `N > 0`, the congruence quotient `SL(2, ℤ) ⧸ Γ(N)` is finite. -/
lemma finite_congruenceQuotient {N : ℕ} (hN : 0 < N) :
    Finite (SL(2, ℤ) ⧸ principalCongruence N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact Finite.of_equiv (SL(2, ZMod N)) (congruenceQuotientEquiv N).symm.toEquiv

/-! ### Section 2: Discrete Laplacians, Edge Expansion, and Cheeger's Inequality -/

/-- A finite subset `S` of a group `G` is symmetric if it is closed under inversion. -/
def IsSymmetricSet {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∀ s ∈ S, s⁻¹ ∈ S

/-- The Dirichlet energy `∑ s ∈ S, ∑ x : X, ‖f (s • x) - f x‖ ^ 2` of a function `f : X → ℂ`
on a finite `G`-set `X` with respect to a finite subset `S ⊆ G`. -/
noncomputable def dirichletEnergy {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (S : Finset G) (f : X → ℂ) : ℝ :=
  ∑ s ∈ S, ∑ x : X, ‖f (s • x) - f x‖ ^ 2

/-- The discrete Laplacian `(Δ_S f)(x) = ∑ s ∈ S, (f x - f (s • x))` on a finite `G`-set `X`. -/
def discreteLaplacian {G X : Type*} [Group G] [MulAction G X]
    (S : Finset G) (f : X → ℂ) : X → ℂ :=
  fun x => ∑ s ∈ S, (f x - f (s • x))

/-- For a symmetric subset `S`, the Laplacian quadratic form equals half the Dirichlet energy. -/
lemma inner_discreteLaplacian_eq_half_dirichletEnergy {G X : Type*} [Group G]
    [MulAction G X] [Fintype X] {S : Finset G} (hS : IsSymmetricSet S) (f : X → ℂ) :
    (∑ x : X, star (f x) * discreteLaplacian S f x) =
      ((dirichletEnergy S f / 2 : ℝ) : ℂ) := by
  have hnorm : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = star z * z := by
    intro z
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
      Complex.star_def]
  have h1 : ∀ s : G, ∑ x : X, star (f (s • x)) * f (s • x) = ∑ x : X, star (f x) * f x :=
    fun s => Equiv.sum_comp (MulAction.toPerm s) (fun x => star (f x) * f x)
  have h2 : ∀ s : G, ∑ x : X, star (f (s • x)) * f x = ∑ x : X, star (f x) * f (s⁻¹ • x) := by
    intro s
    have := Equiv.sum_comp (MulAction.toPerm s) (fun x => star (f x) * f (s⁻¹ • x))
    simpa [MulAction.toPerm_apply, inv_smul_smul] using this
  have h3 : ∑ s ∈ S, ∑ x : X, star (f x) * f (s⁻¹ • x) =
      ∑ s ∈ S, ∑ x : X, star (f x) * f (s • x) :=
    Finset.sum_bij (fun s _ => s⁻¹) (fun s hs => hS s hs)
      (fun _ _ _ _ h => inv_injective h)
      (fun s hs => ⟨s⁻¹, hS s hs, inv_inv s⟩) (fun _ _ => rfl)
  have hlhs : ((dirichletEnergy S f : ℝ) : ℂ) =
      2 * (∑ s ∈ S, ∑ x : X, star (f x) * f x - ∑ s ∈ S, ∑ x : X, star (f x) * f (s • x)) := by
    unfold dirichletEnergy
    push_cast
    simp_rw [hnorm, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h2, h3]
    ring
  have hrhs : ∑ x : X, star (f x) * discreteLaplacian S f x =
      ∑ s ∈ S, ∑ x : X, star (f x) * f x - ∑ s ∈ S, ∑ x : X, star (f x) * f (s • x) := by
    unfold discreteLaplacian
    simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := S),
      Finset.sum_comm (s := Finset.univ) (t := S)]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, hlhs, hrhs]
  ring

/-- The directed edge boundary `{(x, s) ∈ A × S | s • x ∉ A}` of a vertex subset `A ⊆ X`. -/
def edgeBoundary {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (S : Finset G) (A : Finset X) : Finset (X × G) :=
  (A ×ˢ S).filter (fun p => p.2 • p.1 ∉ A)

/-- For a symmetric subset `S`, the Dirichlet energy of the indicator of `A` equals
twice the cardinality of the edge boundary of `A`. -/
lemma dirichletEnergy_indicator_eq_two_mul_card_edgeBoundary {G X : Type*} [Group G]
    [MulAction G X] [Fintype X] [DecidableEq X] {S : Finset G} (hS : IsSymmetricSet S)
    (A : Finset X) :
    dirichletEnergy S (fun x => if x ∈ A then (1 : ℂ) else 0) =
      2 * ((edgeBoundary S A).card : ℝ) := by
  have hpoint : ∀ s ∈ S, ∀ x : X,
      ‖(if s • x ∈ A then (1 : ℂ) else 0) - (if x ∈ A then (1 : ℂ) else 0)‖ ^ 2 =
        (if x ∈ A ∧ s • x ∉ A then (1 : ℝ) else 0) +
        (if x ∉ A ∧ s • x ∈ A then (1 : ℝ) else 0) := by
    intro s _ x
    by_cases hx : x ∈ A <;> by_cases hsx : s • x ∈ A <;> simp [hx, hsx]
  have hsplit :
      ∑ s ∈ S, ∑ x : X,
          ‖(if s • x ∈ A then (1 : ℂ) else 0) - (if x ∈ A then (1 : ℂ) else 0)‖ ^ 2 =
        (∑ s ∈ S, ∑ x : X, if x ∈ A ∧ s • x ∉ A then (1 : ℝ) else 0) +
        (∑ s ∈ S, ∑ x : X, if x ∉ A ∧ s • x ∈ A then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hpoint s hs x
  have hsym :
      (∑ s ∈ S, ∑ x : X, if x ∉ A ∧ s • x ∈ A then (1 : ℝ) else 0) =
        ∑ s ∈ S, ∑ x : X, if x ∈ A ∧ s • x ∉ A then (1 : ℝ) else 0 := by
    refine Finset.sum_nbij' (fun s => s⁻¹) (fun s => s⁻¹)
      (fun s hs => hS s hs) (fun s hs => hS s hs)
      (fun s _ => inv_inv s) (fun s _ => inv_inv s) (fun s _ => ?_)
    refine (Finset.sum_congr rfl fun x _ => ?_).trans
      (Equiv.sum_comp (MulAction.toPerm s)
        (fun y => if y ∈ A ∧ s⁻¹ • y ∉ A then (1 : ℝ) else 0))
    simp [MulAction.toPerm_apply, inv_smul_smul, and_comm]
  have hcard :
      ((edgeBoundary S A).card : ℝ) =
        ∑ s ∈ S, ∑ x : X, if x ∈ A ∧ s • x ∉ A then (1 : ℝ) else 0 := by
    unfold edgeBoundary
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_and]
    rw [Finset.sum_ite_mem Finset.univ A, Finset.univ_inter]
  unfold dirichletEnergy
  rw [hsplit, hsym, ← two_mul, hcard]

/-- A finite `G`-set `X` with finite subset `S ⊆ G` has discrete Laplacian spectral gap `lam`
if `lam > 0` and every zero-mean function `f : X → ℂ` satisfies
`lam * ∑ x, ‖f x‖ ^ 2 ≤ dirichletEnergy S f / 2`. -/
def HasSpectralGap {G : Type*} (X : Type*) [Group G] [MulAction G X] [Fintype X]
    (S : Finset G) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ f : X → ℂ, (∑ x : X, f x) = 0 →
    lam * (∑ x : X, ‖f x‖ ^ 2) ≤ dirichletEnergy S f / 2

/-- A finite `G`-set `X` with finite subset `S ⊆ G` has edge expansion (Cheeger constant) `h`
if `h > 0` and every subset `A ⊆ X` with `2 * |A| ≤ |X|` satisfies
`h * |A| ≤ |edgeBoundary S A|`. -/
def HasEdgeExpansion {G : Type*} (X : Type*) [Group G] [MulAction G X] [Fintype X]
    [DecidableEq X] (S : Finset G) (h : ℝ) : Prop :=
  0 < h ∧ ∀ A : Finset X, 2 * A.card ≤ Fintype.card X →
    h * (A.card : ℝ) ≤ ((edgeBoundary S A).card : ℝ)

/-- Easy direction of the discrete Cheeger inequality: spectral gap `lam` implies
edge expansion `lam / 2`. -/
theorem hasEdgeExpansion_of_hasSpectralGap {G : Type*} (X : Type*) [Group G]
    [MulAction G X] [Fintype X] [DecidableEq X] (S : Finset G) (hS : IsSymmetricSet S)
    (lam : ℝ) (hgap : HasSpectralGap X S lam) :
    HasEdgeExpansion X S (lam / 2) := by
  refine ⟨by linarith [hgap.1], fun A hA => ?_⟩
  by_cases hA0 : A.card = 0
  · simp [hA0]
  have hXpos : 0 < Fintype.card X := by omega
  let c : ℝ := (A.card : ℝ) / (Fintype.card X : ℝ)
  let f : X → ℂ := fun x => (if x ∈ A then (1 : ℂ) else 0) - (c : ℂ)
  have hsum : (∑ x : X, f x) = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hX_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c]
    push_cast
    field_simp
    ring
  have henergy : dirichletEnergy S f = 2 * ((edgeBoundary S A).card : ℝ) := by
    rw [← dirichletEnergy_indicator_eq_two_mul_card_edgeBoundary hS A]
    simp only [dirichletEnergy, f, sub_sub_sub_cancel_right]
  have hnorm : ∑ x : X, ‖f x‖ ^ 2 = (A.card : ℝ) * (1 - c) := by
    rw [← Finset.sum_add_sum_compl A]
    have hA_sum : ∑ x ∈ A, ‖f x‖ ^ 2 = (A.card : ℝ) * (1 - c) ^ 2 := by
      calc ∑ x ∈ A, ‖f x‖ ^ 2
          = ∑ _x ∈ A, (1 - c) ^ 2 := Finset.sum_congr rfl fun x hx => by
              simp [f, hx, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, sq_abs]
        _ = (A.card : ℝ) * (1 - c) ^ 2 := by simp
    have hAc_sum : ∑ x ∈ Aᶜ, ‖f x‖ ^ 2 = ((Fintype.card X : ℝ) - (A.card : ℝ)) * c ^ 2 := by
      calc ∑ x ∈ Aᶜ, ‖f x‖ ^ 2
          = ∑ _x ∈ Aᶜ, c ^ 2 := Finset.sum_congr rfl fun x hx => by
              have hx' : x ∉ A := Finset.mem_compl.mp hx
              simp [f, hx', Complex.norm_real, sq_abs]
        _ = (Aᶜ.card : ℝ) * c ^ 2 := by simp
        _ = ((Fintype.card X : ℝ) - (A.card : ℝ)) * c ^ 2 := by
              rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]
    rw [hA_sum, hAc_sum]
    have hX_ne : (Fintype.card X : ℝ) ≠ 0 := by positivity
    dsimp only [c]
    field_simp
    ring
  have hstep := hgap.2 f hsum
  rw [hnorm, henergy] at hstep
  have hc : c ≤ 1 / 2 := by
    dsimp only [c]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) * (A.card : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hA
    linarith
  have hhalf : (A.card : ℝ) / 2 ≤ (A.card : ℝ) * (1 - c) := by
    have : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlam : 0 < lam := hgap.1
  nlinarith

/-- Every real-valued function on a finite type admits a median `m` such that at most half
the elements satisfy `u x > m` and at most half satisfy `u x < m`. -/
private lemma exists_median_real {X : Type*} [Fintype X] (u : X → ℝ) :
    ∃ m : ℝ, 2 * (Finset.univ.filter (fun x => m < u x)).card ≤ Fintype.card X ∧
      2 * (Finset.univ.filter (fun x => u x < m)).card ≤ Fintype.card X := by
  classical
  by_cases hX : IsEmpty X
  · refine ⟨0, ?_, ?_⟩ <;> simp [Fintype.card_eq_zero]
  · rw [not_isEmpty_iff] at hX
    let V : Finset ℝ := Finset.univ.image u
    have hVne : V.Nonempty := Finset.univ_nonempty.image u
    let S : Finset ℝ := V.filter (fun m =>
      2 * (Finset.univ.filter (fun x => m < u x)).card ≤ Fintype.card X)
    have hSne : S.Nonempty := by
      refine ⟨V.max' hVne, Finset.mem_filter.mpr ⟨Finset.max'_mem V hVne, ?_⟩⟩
      have hempty : Finset.univ.filter (fun x => V.max' hVne < u x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _
        exact not_lt.mpr (Finset.le_max' V (u x) (Finset.mem_image_of_mem u (Finset.mem_univ x)))
      rw [hempty, Finset.card_empty]
      omega
    let m : ℝ := S.min' hSne
    have hmS : m ∈ S := Finset.min'_mem S hSne
    have hm1 : 2 * (Finset.univ.filter (fun x => m < u x)).card ≤ Fintype.card X :=
      (Finset.mem_filter.mp hmS).2
    refine ⟨m, by convert hm1, ?_⟩
    set L : Finset X := Finset.univ.filter (fun x => u x < m)
    by_cases hL : L.Nonempty
    · let m' : ℝ := (L.image u).max' (hL.image u)
      have hm'mem : m' ∈ L.image u := Finset.max'_mem (L.image u) (hL.image u)
      rcases Finset.mem_image.mp hm'mem with ⟨x₀, hx₀L, hx₀eq⟩
      have hm'lt : m' < m := by
        rw [← hx₀eq]
        exact (Finset.mem_filter.mp hx₀L).2
      have hm'V : m' ∈ V := hx₀eq ▸ Finset.mem_image_of_mem u (Finset.mem_univ x₀)
      have hm'notS : m' ∉ S := fun h => not_le.mpr hm'lt (Finset.min'_le S m' h)
      have hR'gt : Fintype.card X <
          2 * (Finset.univ.filter (fun x => m' < u x)).card := by
        by_contra hle
        exact hm'notS (Finset.mem_filter.mpr ⟨hm'V, not_lt.mp hle⟩)
      have hdisj : Disjoint L (Finset.univ.filter (fun x => m' < u x)) := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        have hle : u x ≤ m' :=
          Finset.le_max' (L.image u) (u x) (Finset.mem_image_of_mem u hxL)
        exact not_lt.mpr hle (Finset.mem_filter.mp hxR).2
      have hsum : L.card + (Finset.univ.filter (fun x => m' < u x)).card ≤ Fintype.card X := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      rw [hL, Finset.card_empty]
      omega

/-- Discrete coarea lower bound: for any nonnegative `q : X → ℝ` supported on at most half
the vertices, edge expansion `h` yields `2 * h * ∑ q ≤ ∑ s, ∑ x, |q (s • x) - q x|`. -/
private lemma coarea_expansion_lower_bound {G X : Type*} [Group G] [MulAction G X]
    [Fintype X] [DecidableEq X] {S : Finset G} (hS : IsSymmetricSet S) {h : ℝ}
    (hexp : HasEdgeExpansion X S h) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hsupp : 2 * (Finset.univ.filter (fun x => 0 < q x)).card ≤ Fintype.card X) :
    2 * h * (∑ x : X, q x) ≤ ∑ s ∈ S, ∑ x : X, |q (s • x) - q x| := by
  induction hn : (Finset.univ.filter (fun x => 0 < q x)).card using Nat.strong_induction_on
    generalizing q with
  | _ n ih =>
    set A := Finset.univ.filter (fun x => 0 < q x)
    by_cases hA : A.Nonempty
    · obtain ⟨x₀, hx₀A, hx₀min⟩ := Finset.exists_min_image A q hA
      set m := q x₀
      have hm : 0 < m := (Finset.mem_filter.mp hx₀A).2
      let q' : X → ℝ := fun x => if x ∈ A then q x - m else 0
      have hq' : ∀ x, 0 ≤ q' x := by
        intro x
        simp only [q']
        split_ifs with hx
        · linarith [hx₀min x hx]
        · rfl
      have hsub : Finset.univ.filter (fun x => 0 < q' x) ⊂ A := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x₀, hx₀A, ?_⟩
          simp [q', hx₀A, m]
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, q'] at hx
          by_contra hxA
          simp [hxA] at hx
      have hcard : (Finset.univ.filter (fun x => 0 < q' x)).card < n := by
        rw [← hn]
        exact Finset.card_lt_card hsub
      have hsupp' : 2 * (Finset.univ.filter (fun x => 0 < q' x)).card ≤ Fintype.card X := by
        have := Finset.card_lt_card hsub
        omega
      have hih := ih _ hcard q' hq' hsupp' rfl
      have hq_eq : ∀ x, q x = q' x + if x ∈ A then m else 0 := by
        intro x
        simp only [q']
        split_ifs with hx
        · ring
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
          linarith [hq x]
      have hsum_q : ∑ x : X, q x = (∑ x : X, q' x) + m * (A.card : ℝ) := by
        simp_rw [hq_eq, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]
      have habs : ∀ x y : X, |q y - q x| = |q' y - q' x| +
          m * ‖(if y ∈ A then (1 : ℂ) else 0) - (if x ∈ A then (1 : ℂ) else 0)‖ ^ 2 := by
        intro x y
        by_cases hy : y ∈ A <;> by_cases hx : x ∈ A
        · simp only [q', hy, hx, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero, add_zero]
          ring_nf
        · have hqx : q x = 0 := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
            linarith [hq x]
          simp only [q', hy, hx, ↓reduceIte, hqx, sub_zero, norm_one, one_pow, mul_one]
          rw [abs_of_nonneg (by linarith [hx₀min y hy, hm]),
            abs_of_nonneg (by linarith [hx₀min y hy])]
          ring
        · have hqy : q y = 0 := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
            linarith [hq y]
          simp only [q', hy, hx, ↓reduceIte, hqy, zero_sub, abs_neg, norm_neg, norm_one,
            one_pow, mul_one]
          rw [abs_of_nonneg (by linarith [hx₀min x hx, hm]),
            abs_of_nonneg (by linarith [hx₀min x hx])]
          ring
        · have hqx : q x = 0 := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
            linarith [hq x]
          have hqy : q y = 0 := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
            linarith [hq y]
          simp [q', hy, hx, hqx, hqy]
      have hsum_abs : ∑ s ∈ S, ∑ x : X, |q (s • x) - q x| =
          (∑ s ∈ S, ∑ x : X, |q' (s • x) - q' x|) +
            m * (2 * ((edgeBoundary S A).card : ℝ)) := by
        simp_rw [habs, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [← dirichletEnergy_indicator_eq_two_mul_card_edgeBoundary hS A]
        rfl
      have hexpA : h * (A.card : ℝ) ≤ ((edgeBoundary S A).card : ℝ) := hexp.2 A hsupp
      rw [hsum_q, hsum_abs]
      nlinarith
    · have hq0 : ∀ x, q x = 0 := by
        intro x
        have hx : x ∉ A := fun h => hA ⟨x, h⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        linarith [hq x]
      simp [hq0]

/-- For a nonnegative real function `g` supported on at most half the vertices,
edge expansion `h` implies `h ^ 2 / (2 * |S|) * ∑ g^2 ≤ (∑ s, ∑ x, (g(s•x) - g x)^2) / 2`. -/
private lemma dirichletEnergy_nonneg_ge_of_hasEdgeExpansion {G X : Type*} [Group G]
    [MulAction G X] [Fintype X] [DecidableEq X] {S : Finset G} (hS : IsSymmetricSet S)
    (hSne : S.Nonempty) {h : ℝ} (hexp : HasEdgeExpansion X S h) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x)
    (hsupp : 2 * (Finset.univ.filter (fun x => 0 < g x)).card ≤ Fintype.card X) :
    (h ^ 2 / (2 * (S.card : ℝ))) * (∑ x : X, g x ^ 2) ≤
      (∑ s ∈ S, ∑ x : X, (g (s • x) - g x) ^ 2) / 2 := by
  set A : ℝ := ∑ x : X, g x ^ 2
  set D : ℝ := ∑ s ∈ S, ∑ x : X, (g (s • x) - g x) ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun x _ => sq_nonneg (g x)
  have hD_nonneg : 0 ≤ D :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  rcases hA_nonneg.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, mul_zero]
    linarith
  have hsupp_sq : 2 * (Finset.univ.filter (fun x => 0 < g x ^ 2)).card ≤ Fintype.card X := by
    convert hsupp using 3
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hgx
      nlinarith [hg x]
    · intro hgx
      positivity
  have hcoarea : 2 * h * A ≤ ∑ s ∈ S, ∑ x : X, |g (s • x) ^ 2 - g x ^ 2| :=
    coarea_expansion_lower_bound hS hexp (fun x => g x ^ 2) (fun x => sq_nonneg (g x)) hsupp_sq
  have hrew :
      ∑ s ∈ S, ∑ x : X, |g (s • x) ^ 2 - g x ^ 2| =
        ∑ p ∈ S ×ˢ (Finset.univ : Finset X), |g (p.1 • p.2) - g p.2| * (g (p.1 • p.2) + g p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
    have hdiff : g (s • x) ^ 2 - g x ^ 2 = (g (s • x) - g x) * (g (s • x) + g x) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (hg (s • x)) (hg x))]
  have hcs :
      (∑ p ∈ S ×ˢ (Finset.univ : Finset X), |g (p.1 • p.2) - g p.2| * (g (p.1 • p.2) + g p.2)) ^ 2 ≤
        (∑ p ∈ S ×ˢ (Finset.univ : Finset X), |g (p.1 • p.2) - g p.2| ^ 2) *
          (∑ p ∈ S ×ˢ (Finset.univ : Finset X), (g (p.1 • p.2) + g p.2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ Finset.univ)
      (fun p => |g (p.1 • p.2) - g p.2|) (fun p => g (p.1 • p.2) + g p.2)
  have hfac1 :
      ∑ p ∈ S ×ˢ (Finset.univ : Finset X), |g (p.1 • p.2) - g p.2| ^ 2 = D := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => sq_abs _
  have hfac2 :
      ∑ p ∈ S ×ˢ (Finset.univ : Finset X), (g (p.1 • p.2) + g p.2) ^ 2 ≤ 4 * (S.card : ℝ) * A := by
    rw [Finset.sum_product]
    calc
      ∑ s ∈ S, ∑ x : X, (g (s • x) + g x) ^ 2
          ≤ ∑ s ∈ S, ∑ x : X, (2 * g (s • x) ^ 2 + 2 * g x ^ 2) := by
            refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x _ => ?_
            nlinarith [sq_nonneg (g (s • x) - g x)]
      _ = ∑ s ∈ S, (2 * (∑ x : X, g (s • x) ^ 2) + 2 * A) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ s ∈ S, (4 * A) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hperm : ∑ x : X, g (s • x) ^ 2 = A :=
              Equiv.sum_comp (MulAction.toPerm s) (fun x => g x ^ 2)
            rw [hperm]
            ring
      _ = 4 * (S.card : ℝ) * A := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  have hsq : (2 * h * A) ^ 2 ≤ D * (4 * (S.card : ℝ) * A) := by
    calc
      (2 * h * A) ^ 2
          ≤ (∑ s ∈ S, ∑ x : X, |g (s • x) ^ 2 - g x ^ 2|) ^ 2 :=
            pow_le_pow_left₀ (by nlinarith [hexp.1]) hcoarea 2
      _ = (∑ p ∈ S ×ˢ (Finset.univ : Finset X),
            |g (p.1 • p.2) - g p.2| * (g (p.1 • p.2) + g p.2)) ^ 2 := by rw [hrew]
      _ ≤ (∑ p ∈ S ×ˢ (Finset.univ : Finset X), |g (p.1 • p.2) - g p.2| ^ 2) *
            (∑ p ∈ S ×ˢ (Finset.univ : Finset X), (g (p.1 • p.2) + g p.2) ^ 2) := hcs
      _ = D * (∑ p ∈ S ×ˢ (Finset.univ : Finset X), (g (p.1 • p.2) + g p.2) ^ 2) := by
            rw [hfac1]
      _ ≤ D * (4 * (S.card : ℝ) * A) := mul_le_mul_of_nonneg_left hfac2 hD_nonneg
  have hkey : h ^ 2 * A ≤ (S.card : ℝ) * D := by nlinarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Discrete Cheeger inequality: edge expansion `h` on a finite `G`-set with nonempty
symmetric generating set `S` implies discrete Laplacian spectral gap `h ^ 2 / (2 * |S|)`. -/
theorem hasSpectralGap_of_hasEdgeExpansion {G : Type*} (X : Type*) [Group G]
    [MulAction G X] [Fintype X] [DecidableEq X] (S : Finset G) (hS : IsSymmetricSet S)
    (hSne : S.Nonempty) (h : ℝ) (hexp : HasEdgeExpansion X S h) :
    HasSpectralGap X S (h ^ 2 / (2 * (S.card : ℝ))) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hlam : 0 < h ^ 2 / (2 * (S.card : ℝ)) := by
    have hh : 0 < h := hexp.1
    positivity
  refine ⟨hlam, fun f hf => ?_⟩
  have hreal : ∀ u : X → ℝ, (∑ x : X, u x) = 0 →
      (h ^ 2 / (2 * (S.card : ℝ))) * (∑ x : X, u x ^ 2) ≤
        (∑ s ∈ S, ∑ x : X, (u (s • x) - u x) ^ 2) / 2 := by
    intro u hu
    obtain ⟨m, hm_gt, hm_lt⟩ := exists_median_real u
    let gp : X → ℝ := fun x => max (u x - m) 0
    let gm : X → ℝ := fun x => max (m - u x) 0
    have hgp_nn : ∀ x, 0 ≤ gp x := fun x => le_max_right _ _
    have hgm_nn : ∀ x, 0 ≤ gm x := fun x => le_max_right _ _
    have hgp_supp : 2 * (Finset.univ.filter (fun x => 0 < gp x)).card ≤ Fintype.card X := by
      have hfilt : Finset.univ.filter (fun x => 0 < gp x) =
          Finset.univ.filter (fun x => m < u x) := by
        ext x
        simp [gp, sub_pos]
      rw [hfilt]
      exact hm_gt
    have hgm_supp : 2 * (Finset.univ.filter (fun x => 0 < gm x)).card ≤ Fintype.card X := by
      have hfilt : Finset.univ.filter (fun x => 0 < gm x) =
          Finset.univ.filter (fun x => u x < m) := by
        ext x
        simp [gm, sub_pos]
      rw [hfilt]
      exact hm_lt
    have h1 := dirichletEnergy_nonneg_ge_of_hasEdgeExpansion hS hSne hexp gp hgp_nn hgp_supp
    have h2 := dirichletEnergy_nonneg_ge_of_hasEdgeExpansion hS hSne hexp gm hgm_nn hgm_supp
    have hsum_sq : ∑ x : X, u x ^ 2 ≤ (∑ x : X, gp x ^ 2) + (∑ x : X, gm x ^ 2) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ x : X, gp x ^ 2 + gm x ^ 2 = (u x - m) ^ 2 := by
        intro x
        rcases le_total m (u x) with hle | hle
        · simp [gp, gm, max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
        · simp [gp, gm, max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
          ring
      simp_rw [hpt]
      have hexpand : ∑ x : X, (u x - m) ^ 2 =
          (∑ x : X, u x ^ 2) - 2 * m * (∑ x : X, u x) + ∑ _x : X, m ^ 2 := by
        have : ∀ x : X, (u x - m) ^ 2 = u x ^ 2 - 2 * m * u x + m ^ 2 := fun x => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexpand, hu, mul_zero, sub_zero]
      have hm2 : 0 ≤ ∑ _x : X, m ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg m)
      linarith
    have hdiff_le : ∀ s ∈ S, ∀ x : X,
        (gp (s • x) - gp x) ^ 2 + (gm (s • x) - gm x) ^ 2 ≤ (u (s • x) - u x) ^ 2 := by
      intro s _ x
      dsimp only [gp, gm]
      rcases le_total m (u (s • x)) with h1x | h1x <;> rcases le_total m (u x) with h2x | h2x
      · rw [max_eq_left (sub_nonneg.mpr h1x), max_eq_left (sub_nonneg.mpr h2x),
            max_eq_right (sub_nonpos.mpr h1x), max_eq_right (sub_nonpos.mpr h2x)]
        nlinarith
      · rw [max_eq_left (sub_nonneg.mpr h1x), max_eq_right (sub_nonpos.mpr h2x),
            max_eq_right (sub_nonpos.mpr h1x), max_eq_left (sub_nonneg.mpr h2x)]
        nlinarith
      · rw [max_eq_right (sub_nonpos.mpr h1x), max_eq_left (sub_nonneg.mpr h2x),
            max_eq_left (sub_nonneg.mpr h1x), max_eq_right (sub_nonpos.mpr h2x)]
        nlinarith
      · rw [max_eq_right (sub_nonpos.mpr h1x), max_eq_right (sub_nonpos.mpr h2x),
            max_eq_left (sub_nonneg.mpr h1x), max_eq_left (sub_nonneg.mpr h2x)]
        nlinarith
    have hdir_le :
        (∑ s ∈ S, ∑ x : X, (gp (s • x) - gp x) ^ 2) +
          (∑ s ∈ S, ∑ x : X, (gm (s • x) - gm x) ^ 2) ≤
          ∑ s ∈ S, ∑ x : X, (u (s • x) - u x) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun s hs => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun x _ => hdiff_le s hs x)
    have hmul : (h ^ 2 / (2 * (S.card : ℝ))) * (∑ x : X, u x ^ 2) ≤
        (h ^ 2 / (2 * (S.card : ℝ))) * ((∑ x : X, gp x ^ 2) + (∑ x : X, gm x ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_sq hlam.le
    linarith
  have hre_sum : (∑ x : X, (f x).re) = 0 := by
    simpa using congrArg Complex.re hf
  have him_sum : (∑ x : X, (f x).im) = 0 := by
    simpa using congrArg Complex.im hf
  have hre := hreal (fun x => (f x).re) hre_sum
  have him := hreal (fun x => (f x).im) him_sum
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum_f : (∑ x : X, ‖f x‖ ^ 2) =
      (∑ x : X, (f x).re ^ 2) + (∑ x : X, (f x).im ^ 2) := by
    simp_rw [hnorm_sq, Finset.sum_add_distrib]
  have hdir_f : dirichletEnergy S f =
      (∑ s ∈ S, ∑ x : X, ((f (s • x)).re - (f x).re) ^ 2) +
        (∑ s ∈ S, ∑ x : X, ((f (s • x)).im - (f x).im) ^ 2) := by
    unfold dirichletEnergy
    simp_rw [hnorm_sq, Complex.sub_re, Complex.sub_im, Finset.sum_add_distrib]
  rw [hsum_f, hdir_f]
  linarith

/-! ### Section 3: Unitary Representations, Kazhdan Constants, and Property `(τ)` -/

/-- A group `Q` with finite subset `T ⊆ Q` has Kazhdan constant `ε`
if `ε > 0` and every unitary representation `ρ : Q →* (H ≃ₗᵢ[ℂ] H)` without nonzero
`Q`-invariant vectors satisfies `∀ v : H, ∃ t ∈ T, ε * ‖v‖ ≤ ‖ρ t v - v‖`. -/
def HasKazhdanConstant {Q : Type u} [Group Q] (T : Finset Q) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Q →* (H ≃ₗᵢ[ℂ] H)),
    (∀ v : H, (∀ q : Q, ρ q v = v) → v = 0) →
    ∀ v : H, ∃ t ∈ T, ε * ‖v‖ ≤ ‖ρ t v - v‖

/-- A Kazhdan constant `ε` on a finite group `Q` implies a discrete Laplacian spectral gap
`ε ^ 2 / 2` on the Cayley graph `Cay(Q, T)`. -/
theorem hasSpectralGap_of_hasKazhdanConstant {Q : Type u} [Group Q] [Fintype Q]
    (T : Finset Q) (ε : ℝ) (hkaz : HasKazhdanConstant T ε) :
    HasSpectralGap Q T (ε ^ 2 / 2) := by
  refine ⟨by have := hkaz.1; positivity, fun f hf => ?_⟩
  let H0 : Submodule ℂ (EuclideanSpace ℂ Q) :=
    { carrier := {g | ∑ x : Q, g x = 0}
      add_mem' := fun {g₁ g₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib]
        rw [h₁, h₂, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {g} hg => by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [hg, mul_zero] }
  have hshift_mem : ∀ (q : Q) (g : EuclideanSpace ℂ Q), g ∈ H0 →
      WithLp.toLp 2 (fun x => g (q⁻¹ * x)) ∈ H0 := by
    intro q g hg
    change ∑ x : Q, g (q⁻¹ * x) = 0
    exact (Equiv.sum_comp (Equiv.mulLeft q⁻¹) (fun x => g x)).trans hg
  let U (q : Q) : ↥H0 ≃ₗᵢ[ℂ] ↥H0 :=
    { toFun := fun v => ⟨WithLp.toLp 2 (fun x => v.1 (q⁻¹ * x)), hshift_mem q v.1 v.2⟩
      invFun := fun v => ⟨WithLp.toLp 2 (fun x => v.1 (q * x)), by
        have := hshift_mem q⁻¹ v.1 v.2
        simpa using this⟩
      left_inv := fun v => by apply Subtype.ext; ext x; simp
      right_inv := fun v => by apply Subtype.ext; ext x; simp
      map_add' := fun u v => by apply Subtype.ext; ext x; simp
      map_smul' := fun c v => by apply Subtype.ext; ext x; simp
      norm_map' := fun v => by
        change ‖WithLp.toLp 2 (fun x => v.1 (q⁻¹ * x))‖ = ‖v.1‖
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        exact Equiv.sum_comp (Equiv.mulLeft q⁻¹) (fun x => ‖v.1 x‖ ^ 2) }
  let ρ : Q →* (↥H0 ≃ₗᵢ[ℂ] ↥H0) :=
    { toFun := U
      map_one' := by ext v x; simp [U]
      map_mul' := fun q₁ q₂ => by ext v x; simp [U, mul_assoc] }
  have hnoinv : ∀ v : ↥H0, (∀ q : Q, ρ q v = v) → v = 0 := by
    intro v hv
    have hconst : ∀ x : Q, v.1 x = v.1 1 := by
      intro x
      have hx := congr_arg (fun w : ↥H0 => w.1 1) (hv x⁻¹)
      simpa [ρ, U] using hx
    have hsum : (Fintype.card Q : ℂ) * v.1 1 = 0 := by
      have h0 : ∑ x : Q, v.1 x = 0 := v.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
      exact h0
    have hcard : (Fintype.card Q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hv1 : v.1 1 = 0 := (mul_eq_zero.mp hsum).resolve_left hcard
    apply Subtype.ext
    ext x
    rw [hconst x, hv1]
    rfl
  let v : ↥H0 := ⟨WithLp.toLp 2 f, hf⟩
  obtain ⟨t, htT, ht⟩ := hkaz.2 ↥H0 ρ hnoinv v
  have hsq : ε ^ 2 * ‖v‖ ^ 2 ≤ ‖ρ t v - v‖ ^ 2 := by
    have hnonneg : 0 ≤ ε * ‖v‖ := mul_nonneg hkaz.1.le (norm_nonneg v)
    have hmul := mul_self_le_mul_self hnonneg ht
    linarith [sq (ε * ‖v‖), sq ‖ρ t v - v‖, mul_pow ε ‖v‖ 2]
  have hv_norm : ‖v‖ ^ 2 = ∑ x : Q, ‖f x‖ ^ 2 := by
    change ‖v.1‖ ^ 2 = ∑ x : Q, ‖f x‖ ^ 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hdiff_norm : ‖ρ t v - v‖ ^ 2 = ∑ x : Q, ‖f (t • x) - f x‖ ^ 2 := by
    change ‖(ρ t v - v).1‖ ^ 2 = ∑ x : Q, ‖f (t • x) - f x‖ ^ 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ x : Q, ‖(ρ t v - v).1 x‖ ^ 2
        = ∑ x : Q, ‖f (t⁻¹ * x) - f x‖ ^ 2 := rfl
      _ = ∑ x : Q, ‖f (t⁻¹ * (t * x)) - f (t * x)‖ ^ 2 := by
          exact (Equiv.sum_comp (Equiv.mulLeft t) (fun x => ‖f (t⁻¹ * x) - f x‖ ^ 2)).symm
      _ = ∑ x : Q, ‖f (t • x) - f x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [inv_mul_cancel_left, norm_sub_rev]
          rfl
  have hterm_le : ∑ x : Q, ‖f (t • x) - f x‖ ^ 2 ≤ dirichletEnergy T f :=
    Finset.single_le_sum (f := fun s => ∑ x : Q, ‖f (s • x) - f x‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) htT
  rw [hv_norm, hdiff_norm] at hsq
  linarith

/-- A discrete Laplacian spectral gap `lam` on the Cayley graph `Cay(Q, T)` of a finite group
`Q` with nonempty symmetric subset `T` implies the Kazhdan constant `Real.sqrt (2 * lam / |T|)`
across all unitary representations of `Q`. -/
theorem hasKazhdanConstant_of_hasSpectralGap {Q : Type u} [Group Q] [Fintype Q]
    (T : Finset Q) (_hT : IsSymmetricSet T) (hTne : T.Nonempty) (lam : ℝ)
    (hgap : HasSpectralGap Q T lam) :
    HasKazhdanConstant T (Real.sqrt (2 * lam / (T.card : ℝ))) := by
  have hlam : 0 < lam := hgap.1
  have hTcard : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro H _ _ ρ hinv v
  let F : Q → H := fun x => ρ x⁻¹ v
  have hFnorm : ∀ x : Q, ‖F x‖ = ‖v‖ := fun x => by
    simp [F]
  have hFdiff : ∀ t x : Q, ‖F (t • x) - F x‖ = ‖ρ t v - v‖ := by
    intro t x
    have h1 : F (t • x) - F x = ρ x⁻¹ (ρ t⁻¹ v - v) := by
      simp only [F, smul_eq_mul, mul_inv_rev, map_mul, map_sub,
        LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [h1, (ρ x⁻¹).norm_map, ← (ρ t).norm_map]
    have h2 : ρ t (ρ t⁻¹ v - v) = v - ρ t v := by
      have hmul : (ρ t) ((ρ t⁻¹) v) = v := by
        change (ρ t * ρ t⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [map_sub, hmul]
    rw [h2, norm_sub_rev]
  have hsumF : ∑ x : Q, F x = 0 := by
    apply hinv
    intro q
    rw [map_sum]
    have hstep : ∀ x : Q, ρ q (F x) = F (x * q⁻¹) := by
      intro x
      simp only [F, mul_inv_rev, inv_inv, map_mul, LinearIsometryEquiv.coe_mul,
        Function.comp_apply]
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.mulRight q⁻¹) _ _ (fun _ => rfl)
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range F)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range F)
  let b := stdOrthonormalBasis ℂ W
  let Fw : Q → W := fun x => ⟨F x, Submodule.subset_span (Set.mem_range_self x)⟩
  have hsumFw : ∑ x : Q, Fw x = 0 := by
    apply Subtype.ext
    simp [Fw, hsumF]
  have hparseval : ∀ w : W, ∑ i, ‖inner ℂ (b i) w‖ ^ 2 = ‖w‖ ^ 2 := by
    intro w
    have h1 := PiLp.norm_sq_eq_of_L2 (fun _ => ℂ) (b.repr w)
    rw [b.repr.norm_map] at h1
    simpa [b.repr_apply_apply] using h1.symm
  have hcoord : ∀ i,
      lam * (∑ x : Q, ‖inner ℂ (b i) (Fw x)‖ ^ 2) ≤
        (∑ t ∈ T, ∑ x : Q, ‖inner ℂ (b i) (Fw (t • x) - Fw x)‖ ^ 2) / 2 := by
    intro i
    have hzero : (∑ x : Q, inner ℂ (b i) (Fw x)) = 0 := by
      rw [← inner_sum, hsumFw, inner_zero_right]
    have hspec := hgap.2 (fun x => inner ℂ (b i) (Fw x)) hzero
    simpa only [dirichletEnergy, inner_sub_right] using hspec
  have hsum_coord := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hlhs :
      ∑ i, lam * (∑ x : Q, ‖inner ℂ (b i) (Fw x)‖ ^ 2) =
        lam * (Fintype.card Q : ℝ) * ‖v‖ ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hparseval]
    have hFw_norm : ∀ x : Q, ‖Fw x‖ ^ 2 = ‖v‖ ^ 2 := fun x => by
      change ‖F x‖ ^ 2 = ‖v‖ ^ 2
      rw [hFnorm]
    simp_rw [hFw_norm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hrhs :
      ∑ i, (∑ t ∈ T, ∑ x : Q, ‖inner ℂ (b i) (Fw (t • x) - Fw x)‖ ^ 2) / 2 =
        (Fintype.card Q : ℝ) * (∑ t ∈ T, ‖ρ t v - v‖ ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ t ∈ T,
        ∑ i, ∑ x : Q, ‖inner ℂ (b i) (Fw (t • x) - Fw x)‖ ^ 2 =
          (Fintype.card Q : ℝ) * ‖ρ t v - v‖ ^ 2 := by
      intro t _
      rw [Finset.sum_comm]
      simp_rw [hparseval]
      have hFw_diff : ∀ x : Q, ‖Fw (t • x) - Fw x‖ ^ 2 = ‖ρ t v - v‖ ^ 2 := fun x => by
        change ‖F (t • x) - F x‖ ^ 2 = ‖ρ t v - v‖ ^ 2
        rw [hFdiff]
      simp_rw [hFw_diff]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hsum_coord
  have hQpos : (0 : ℝ) < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : 2 * lam * ‖v‖ ^ 2 ≤ ∑ t ∈ T, ‖ρ t v - v‖ ^ 2 := by
    have h1 : (Fintype.card Q : ℝ) * (2 * lam * ‖v‖ ^ 2) ≤
        (Fintype.card Q : ℝ) * (∑ t ∈ T, ‖ρ t v - v‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left h1 hQpos
  by_contra hcontra
  push Not at hcontra
  have hsq : ∀ t ∈ T, ‖ρ t v - v‖ ^ 2 < (2 * lam / (T.card : ℝ)) * ‖v‖ ^ 2 := by
    intro t ht
    have hlt := hcontra t ht
    have hnn : 0 ≤ ‖ρ t v - v‖ := norm_nonneg _
    have h1 : ‖ρ t v - v‖ ^ 2 < (Real.sqrt (2 * lam / (T.card : ℝ)) * ‖v‖) ^ 2 := by
      nlinarith
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hsum_lt :
      ∑ t ∈ T, ‖ρ t v - v‖ ^ 2 < ∑ _t ∈ T, (2 * lam / (T.card : ℝ)) * ‖v‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hTne hsq
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  have hcancel : (T.card : ℝ) * ((2 * lam / (T.card : ℝ)) * ‖v‖ ^ 2) = 2 * lam * ‖v‖ ^ 2 := by
    field_simp
  linarith

/-- Property `(τ)` of a group `G` with respect to a finite subset `S ⊆ G` and a family `L`
of subgroups of `G`: there exists `ε > 0` such that every unitary representation of `G`
factoring through some `N ∈ L` and having no nonzero `G`-invariant vectors admits no
`(S, ε)`-invariant nonzero vector. -/
def HasPropertyTau {G : Type u} [Group G] (S : Finset G) (L : Set (Subgroup G)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N ∈ L, ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : G →* (H ≃ₗᵢ[ℂ] H)),
    (∀ n ∈ N, π n = 1) →
    (∀ v : H, (∀ g : G, π g v = v) → v = 0) →
    ∀ v : H, ∃ s ∈ S, ε * ‖v‖ ≤ ‖π s v - v‖

/-- Uniform Kazhdan constant across the quotient groups `G ⧸ N` for `N ∈ L` with respect to
the image of `S`. -/
def HasUniformKazhdanConstant {G : Type u} [Group G] (S : Finset G)
    (L : Set (Subgroup G)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N ∈ L, ∀ (_ : N.Normal),
    letI := Classical.decEq (G ⧸ N)
    HasKazhdanConstant (S.image (QuotientGroup.mk : G → G ⧸ N)) ε

/-- Uniform discrete Laplacian spectral gap across the finite Cayley graphs
`Cay(G ⧸ N, S)` for `N ∈ L`. -/
def HasUniformSpectralGap {G : Type u} [Group G] (S : Finset G)
    (L : Set (Subgroup G)) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ N ∈ L, ∀ (_ : N.Normal) (_ : Fintype (G ⧸ N)),
    letI := Classical.decEq (G ⧸ N)
    HasSpectralGap (G ⧸ N) (S.image (QuotientGroup.mk : G → G ⧸ N)) lam

/-- Uniform edge expansion (Cheeger constant) across the finite Cayley graphs
`Cay(G ⧸ N, S)` for `N ∈ L`. -/
def HasUniformEdgeExpansion {G : Type u} [Group G] (S : Finset G)
    (L : Set (Subgroup G)) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∀ N ∈ L, ∀ (_ : N.Normal) (_ : Fintype (G ⧸ N)),
    letI := Classical.decEq (G ⧸ N)
    HasEdgeExpansion (G ⧸ N) (S.image (QuotientGroup.mk : G → G ⧸ N)) h

/-- Lubotzky's Property `(τ)` equivalence theorem: for a group `G`, a nonempty finite symmetric
subset `S ⊆ G`, and a family `L` of finite-index normal subgroups of `G`, the following four
properties are equivalent:
1. `HasPropertyTau S L`,
2. `HasUniformKazhdanConstant S L`,
3. `HasUniformSpectralGap S L`,
4. `HasUniformEdgeExpansion S L`. -/
theorem propertyTau_tfae {G : Type u} [Group G] (S : Finset G)
    (hS : IsSymmetricSet S) (hSne : S.Nonempty) (L : Set (Subgroup G))
    (hnorm : ∀ N ∈ L, N.Normal) (hfin : ∀ N ∈ L, Finite (G ⧸ N)) :
    [HasPropertyTau S L,
     HasUniformKazhdanConstant S L,
     HasUniformSpectralGap S L,
     HasUniformEdgeExpansion S L].TFAE := by
  have hsymm : ∀ (N : Subgroup G) [N.Normal],
      letI := Classical.decEq (G ⧸ N)
      IsSymmetricSet (S.image (QuotientGroup.mk : G → G ⧸ N)) := by
    intro N _
    let := Classical.decEq (G ⧸ N)
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    exact Finset.mem_image.mpr ⟨s⁻¹, hS s hs, rfl⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  tfae_have 1 → 2 := by
    rintro ⟨ε, hε, htau⟩
    refine ⟨ε, hε, fun N hNL hN => ?_⟩
    let := Classical.decEq (G ⧸ N)
    refine ⟨hε, fun H _ _ ρ hinv v => ?_⟩
    let π : G →* (H ≃ₗᵢ[ℂ] H) := ρ.comp (QuotientGroup.mk' N)
    have hker : ∀ n ∈ N, π n = 1 := by
      intro n hn
      change ρ (n : G ⧸ N) = 1
      rw [(QuotientGroup.eq_one_iff n).mpr hn, map_one]
    have hinvG : ∀ w : H, (∀ g : G, π g w = w) → w = 0 := by
      intro w hw
      apply hinv w
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact hw g
    obtain ⟨s, hs, hle⟩ := htau N hNL H π hker hinvG v
    exact ⟨QuotientGroup.mk s, Finset.mem_image_of_mem _ hs, hle⟩
  tfae_have 2 → 1 := by
    rintro ⟨ε, hε, hkaz⟩
    refine ⟨ε, hε, fun N hNL H _ _ π hker hinv v => ?_⟩
    have : N.Normal := hnorm N hNL
    let := Classical.decEq (G ⧸ N)
    let ρ : (G ⧸ N) →* (H ≃ₗᵢ[ℂ] H) := QuotientGroup.lift N π hker
    have hinvQ : ∀ w : H, (∀ q : G ⧸ N, ρ q w = w) → w = 0 := by
      intro w hw
      apply hinv w
      intro g
      exact hw (QuotientGroup.mk g)
    obtain ⟨t, ht, hle⟩ := (hkaz N hNL ‹_›).2 H ρ hinvQ v
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    exact ⟨s, hs, hle⟩
  tfae_have 2 → 3 := by
    rintro ⟨ε, hε, hkaz⟩
    refine ⟨ε ^ 2 / 2, by positivity, fun N hNL hN hF => ?_⟩
    let := Classical.decEq (G ⧸ N)
    exact hasSpectralGap_of_hasKazhdanConstant _ ε (hkaz N hNL hN)
  tfae_have 3 → 4 := by
    rintro ⟨lam, hlam, hgap⟩
    refine ⟨lam / 2, by positivity, fun N hNL hN hF => ?_⟩
    let := Classical.decEq (G ⧸ N)
    exact hasEdgeExpansion_of_hasSpectralGap (G ⧸ N) _ (hsymm N) lam (hgap N hNL hN hF)
  tfae_have 4 → 3 := by
    rintro ⟨h, hh, hexp⟩
    refine ⟨h ^ 2 / (2 * (S.card : ℝ)), by positivity, fun N hNL hN hF => ?_⟩
    let := Classical.decEq (G ⧸ N)
    have hTne : (S.image (QuotientGroup.mk : G → G ⧸ N)).Nonempty := hSne.image _
    have hTpos : (0 : ℝ) < ((S.image (QuotientGroup.mk : G → G ⧸ N)).card : ℝ) :=
      Nat.cast_pos.mpr hTne.card_pos
    have hgapT := hasSpectralGap_of_hasEdgeExpansion (G ⧸ N) _ (hsymm N) hTne h
      (hexp N hNL hN hF)
    refine ⟨by positivity, fun f hf => ?_⟩
    calc (h ^ 2 / (2 * (S.card : ℝ))) * (∑ x : G ⧸ N, ‖f x‖ ^ 2)
        ≤ (h ^ 2 / (2 * ((S.image (QuotientGroup.mk : G → G ⧸ N)).card : ℝ))) *
            (∑ x : G ⧸ N, ‖f x‖ ^ 2) := by
          gcongr
          exact_mod_cast Finset.card_image_le
      _ ≤ dirichletEnergy (S.image (QuotientGroup.mk : G → G ⧸ N)) f / 2 := hgapT.2 f hf
  tfae_have 3 → 2 := by
    rintro ⟨lam, hlam, hgap⟩
    have hε : 0 < Real.sqrt (2 * lam / (S.card : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨Real.sqrt (2 * lam / (S.card : ℝ)), hε, fun N hNL hN => ?_⟩
    have : Finite (G ⧸ N) := hfin N hNL
    let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    let := Classical.decEq (G ⧸ N)
    have hTne : (S.image (QuotientGroup.mk : G → G ⧸ N)).Nonempty := hSne.image _
    have hTpos : (0 : ℝ) < ((S.image (QuotientGroup.mk : G → G ⧸ N)).card : ℝ) :=
      Nat.cast_pos.mpr hTne.card_pos
    have hkazT := hasKazhdanConstant_of_hasSpectralGap _ (hsymm N) hTne lam
      (hgap N hNL hN inferInstance)
    refine ⟨hε, fun H _ _ ρ hinv v => ?_⟩
    obtain ⟨t, ht, hle⟩ := hkazT.2 H ρ hinv v
    refine ⟨t, ht, le_trans ?_ hle⟩
    gcongr
    exact_mod_cast Finset.card_image_le
  tfae_finish

/-! ### Section 4: Specialization to `SL(2, ℤ)` and Congruence Quotients `SL(2, ZMod N)` -/

/-- Transport of `HasKazhdanConstant` across a group isomorphism `Q₁ ≃* Q₂`. -/
private lemma hasKazhdanConstant_map_mulEquiv {Q₁ Q₂ : Type u} [Group Q₁] [Group Q₂]
    [DecidableEq Q₂] (e : Q₁ ≃* Q₂) (T : Finset Q₁) (ε : ℝ) :
    HasKazhdanConstant (T.image e) ε ↔ HasKazhdanConstant T ε := by
  constructor
  · intro ⟨hε, h⟩
    refine ⟨hε, fun H _ _ ρ hinv v => ?_⟩
    have hinv' : ∀ w : H, (∀ q : Q₂, (ρ.comp e.symm.toMonoidHom) q w = w) → w = 0 := by
      intro w hw
      apply hinv w
      intro q
      simpa [e.symm_apply_apply] using hw (e q)
    obtain ⟨t₂, ht₂, hle⟩ := h H (ρ.comp e.symm.toMonoidHom) hinv' v
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht₂
    exact ⟨t, ht, by simpa [e.symm_apply_apply] using hle⟩
  · intro ⟨hε, h⟩
    refine ⟨hε, fun H _ _ ρ hinv v => ?_⟩
    have hinv' : ∀ w : H, (∀ q : Q₁, (ρ.comp e.toMonoidHom) q w = w) → w = 0 := by
      intro w hw
      apply hinv w
      intro q
      simpa [e.apply_symm_apply] using hw (e.symm q)
    obtain ⟨t, ht, hle⟩ := h H (ρ.comp e.toMonoidHom) hinv' v
    exact ⟨e t, Finset.mem_image_of_mem e ht, hle⟩

/-- Transport of `HasSpectralGap` across a group isomorphism `Q₁ ≃* Q₂`. -/
private lemma hasSpectralGap_map_mulEquiv {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₂] (e : Q₁ ≃* Q₂) (T : Finset Q₁) (lam : ℝ) :
    HasSpectralGap Q₂ (T.image e) lam ↔ HasSpectralGap Q₁ T lam := by
  have hE : ∀ f : Q₂ → ℂ, dirichletEnergy (T.image e) f = dirichletEnergy T (f ∘ e) := by
    intro f
    unfold dirichletEnergy
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ‖f (e t * e x) - f (e x)‖ ^ 2 = ‖f (e (t * x)) - f (e x)‖ ^ 2
    rw [map_mul]
  constructor
  · rintro ⟨hlam, h₂⟩
    refine ⟨hlam, fun g hg => ?_⟩
    have hfg : (g ∘ e.symm) ∘ e = g := by ext x; simp
    have hsum : (∑ x : Q₂, (g ∘ e.symm) x) = 0 := by
      rw [← Equiv.sum_comp e.toEquiv]
      simpa using hg
    have hnorm : (∑ x : Q₂, ‖(g ∘ e.symm) x‖ ^ 2) = ∑ x : Q₁, ‖g x‖ ^ 2 := by
      rw [← Equiv.sum_comp e.toEquiv]
      simp
    have hspec := h₂ (g ∘ e.symm) hsum
    rw [hnorm, hE, hfg] at hspec
    exact hspec
  · rintro ⟨hlam, h₁⟩
    refine ⟨hlam, fun f hf => ?_⟩
    have hsum : (∑ x : Q₁, (f ∘ e) x) = 0 := by
      simpa [Function.comp] using (Equiv.sum_comp e.toEquiv f).trans hf
    have hnorm : (∑ x : Q₁, ‖(f ∘ e) x‖ ^ 2) = ∑ x : Q₂, ‖f x‖ ^ 2 := by
      simpa [Function.comp] using Equiv.sum_comp e.toEquiv (fun x => ‖f x‖ ^ 2)
    have hspec := h₁ (f ∘ e) hsum
    rw [hnorm, ← hE] at hspec
    exact hspec

/-- Transport of `HasEdgeExpansion` across a group isomorphism `Q₁ ≃* Q₂`. -/
private lemma hasEdgeExpansion_map_mulEquiv {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂] (e : Q₁ ≃* Q₂)
    (T : Finset Q₁) (h : ℝ) :
    HasEdgeExpansion Q₂ (T.image e) h ↔ HasEdgeExpansion Q₁ T h := by
  have hcard : Fintype.card Q₁ = Fintype.card Q₂ := Fintype.card_congr e.toEquiv
  have hbd : ∀ A : Finset Q₁,
      (edgeBoundary (T.image e) (A.image e)).card = (edgeBoundary T A).card := by
    intro A
    symm
    refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [edgeBoundary, Finset.mem_filter, Finset.mem_product, smul_eq_mul,
        Finset.mem_image] at hp ⊢
      refine ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
      rintro ⟨x, hx, hxe⟩
      apply hp.2
      rw [← map_mul] at hxe
      rwa [← e.injective hxe]
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (e.injective hpq.1) (e.injective hpq.2)
    · rintro ⟨q1, q2⟩ hq
      simp only [edgeBoundary, Finset.mem_filter, Finset.mem_product, smul_eq_mul,
        Finset.mem_image] at hq
      rcases hq.1.1 with ⟨a, ha, rfl⟩
      rcases hq.1.2 with ⟨t, ht, rfl⟩
      refine ⟨(a, t), ?_, rfl⟩
      simp only [edgeBoundary, Finset.mem_filter, Finset.mem_product, smul_eq_mul]
      refine ⟨⟨ha, ht⟩, fun hta => hq.2 ⟨t * a, hta, map_mul e t a⟩⟩
  constructor
  · rintro ⟨hh, hexp⟩
    refine ⟨hh, fun A hA => ?_⟩
    have hA' : 2 * (A.image e).card ≤ Fintype.card Q₂ := by
      rwa [Finset.card_image_of_injective A e.injective, ← hcard]
    have hle := hexp (A.image e) hA'
    rwa [Finset.card_image_of_injective A e.injective, hbd A] at hle
  · rintro ⟨hh, hexp⟩
    refine ⟨hh, fun B hB => ?_⟩
    set A : Finset Q₁ := B.image e.symm
    have hAe : A.image e = B := by
      ext y
      simp [A]
    have hAcard : A.card = B.card := Finset.card_image_of_injective B e.symm.injective
    have hA : 2 * A.card ≤ Fintype.card Q₁ := by
      rwa [hAcard, hcard]
    have hle := hexp A hA
    rw [hAcard, ← hbd A, hAe] at hle
    exact hle

/-- The family `{Γ(N) : N ≥ 1}` of principal congruence subgroups of `SL(2, ℤ)`. -/
def congruenceFamily : Set (Subgroup SL(2, ℤ)) :=
  {H | ∃ N : ℕ, 0 < N ∧ H = principalCongruence N}

/-- Property `(τ)` equivalence for `SL(2, ℤ)` with respect to the principal congruence family
`{Γ(N) : N ≥ 1}`, expressed concretely via the finite congruence quotients `SL(2, ZMod N)`
using strong approximation (`SL(2, ℤ) ⧸ Γ(N) ≃* SL(2, ZMod N)`). -/
theorem propertyTau_SL2Z_congruence_tfae (S : Finset SL(2, ℤ))
    (hS : IsSymmetricSet S) (hSne : S.Nonempty) :
    [HasPropertyTau S congruenceFamily,
     ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, 0 < N →
       HasKazhdanConstant (S.image (modReduction N)) ε,
     ∃ lam : ℝ, 0 < lam ∧ ∀ N : ℕ, (hN : 0 < N) →
       letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
       HasSpectralGap (SL(2, ZMod N)) (S.image (modReduction N)) lam,
     ∃ h : ℝ, 0 < h ∧ ∀ N : ℕ, (hN : 0 < N) →
       letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
       HasEdgeExpansion (SL(2, ZMod N)) (S.image (modReduction N)) h].TFAE := by
  have hnorm : ∀ H ∈ congruenceFamily, H.Normal := by
    rintro H ⟨N, _, rfl⟩
    exact principalCongruence_normal N
  have hfin : ∀ H ∈ congruenceFamily, Finite (SL(2, ℤ) ⧸ H) := by
    rintro H ⟨N, hN, rfl⟩
    exact finite_congruenceQuotient hN
  have himg (N : ℕ) :
      letI := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
      (S.image (QuotientGroup.mk : SL(2, ℤ) → SL(2, ℤ) ⧸ principalCongruence N)).image
        (congruenceQuotientEquiv N) = S.image (modReduction N) := by
    let := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
    rw [Finset.image_image]
    congr 1
  have e1 : HasUniformKazhdanConstant S congruenceFamily ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, 0 < N →
        HasKazhdanConstant (S.image (modReduction N)) ε := by
    constructor
    · rintro ⟨ε, hε, h⟩
      refine ⟨ε, hε, fun N hN => ?_⟩
      let := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
      rw [← himg N, hasKazhdanConstant_map_mulEquiv]
      exact h (principalCongruence N) ⟨N, hN, rfl⟩ (principalCongruence_normal N)
    · rintro ⟨ε, hε, h⟩
      refine ⟨ε, hε, ?_⟩
      rintro H ⟨N, hN, rfl⟩ _
      let := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
      rw [← hasKazhdanConstant_map_mulEquiv (congruenceQuotientEquiv N), himg N]
      exact h N hN
  have e2 : HasUniformSpectralGap S congruenceFamily ↔
      ∃ lam : ℝ, 0 < lam ∧ ∀ N : ℕ, (hN : 0 < N) →
        letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
        HasSpectralGap (SL(2, ZMod N)) (S.image (modReduction N)) lam := by
    constructor
    · rintro ⟨lam, hlam, h⟩
      refine ⟨lam, hlam, fun N hN => ?_⟩
      let : NeZero N := ⟨Nat.ne_of_gt hN⟩
      let : Finite (SL(2, ℤ) ⧸ principalCongruence N) := finite_congruenceQuotient hN
      let : Fintype (SL(2, ℤ) ⧸ principalCongruence N) := Fintype.ofFinite _
      let := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
      rw [← himg N, hasSpectralGap_map_mulEquiv]
      exact h (principalCongruence N) ⟨N, hN, rfl⟩ (principalCongruence_normal N) inferInstance
    · rintro ⟨lam, hlam, h⟩
      refine ⟨lam, hlam, ?_⟩
      rintro H ⟨N, hN, rfl⟩ _ _
      let : NeZero N := ⟨Nat.ne_of_gt hN⟩
      let := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
      rw [← hasSpectralGap_map_mulEquiv (congruenceQuotientEquiv N), himg N]
      exact h N hN
  have e3 : HasUniformEdgeExpansion S congruenceFamily ↔
      ∃ h : ℝ, 0 < h ∧ ∀ N : ℕ, (hN : 0 < N) →
        letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
        HasEdgeExpansion (SL(2, ZMod N)) (S.image (modReduction N)) h := by
    constructor
    · rintro ⟨h, hh, hexp⟩
      refine ⟨h, hh, fun N hN => ?_⟩
      let : NeZero N := ⟨Nat.ne_of_gt hN⟩
      let : Finite (SL(2, ℤ) ⧸ principalCongruence N) := finite_congruenceQuotient hN
      let : Fintype (SL(2, ℤ) ⧸ principalCongruence N) := Fintype.ofFinite _
      let := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
      rw [← himg N, hasEdgeExpansion_map_mulEquiv]
      exact hexp (principalCongruence N) ⟨N, hN, rfl⟩ (principalCongruence_normal N) inferInstance
    · rintro ⟨h, hh, hexp⟩
      refine ⟨h, hh, ?_⟩
      rintro H ⟨N, hN, rfl⟩ _ _
      let : NeZero N := ⟨Nat.ne_of_gt hN⟩
      let := Classical.decEq (SL(2, ℤ) ⧸ principalCongruence N)
      rw [← hasEdgeExpansion_map_mulEquiv (congruenceQuotientEquiv N), himg N]
      exact hexp N hN
  rw [← e1, ← e2, ← e3]
  exact propertyTau_tfae S hS hSne congruenceFamily hnorm hfin

end PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.CongruenceQuotientsExpansion
