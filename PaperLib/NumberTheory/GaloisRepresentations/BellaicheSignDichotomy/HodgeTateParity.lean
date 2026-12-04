module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-!
# Hodge–Tate Weight Combinatorics, Conjugate-Self-Dual Parity Laws, and CHT Dominant Weights

This module develops, unconditionally under standard Lean axioms, the combinatorics, reflection
rigidity, parity obstructions, multiplier sign congruences, and dominant highest-weight
parameterizations of labeled Hodge–Tate weights for regular algebraic conjugate-self-dual and
polarized Galois representations over CM extensions $E / F^+$, following Clozel–Harris–Taylor
(*Publ. Math. Inst. Hautes Études Sci.* 108, 2008, §§1–3) and Barnet-Lamb–Gee–Geraghty–Taylor
(*Ann. of Math.* (2) 179, 2014, §2.1).

## Main declarations

- `CMPlaceInvolution`, `CMPlaceInvolution.IsCMFixedPointFree`,
  `CMPlaceInvolution.even_card_of_isCMFixedPointFree`
- `HodgeTateProfile`, `IsRegularHT`, `dualTwistHT`, `tateTwistHT`, `htMultiset`,
  `monotone_eq_of_multiset_map_eq`, `strictMono_eq_of_multiset_map_eq`,
  `strictMono_eq_of_finset_image_eq`, `IsConjugateSelfDualHT`,
  `IsRegularHT.forall_multiset_eq_iff_isConjugateSelfDualHT`
- `IsParallelProfile`, `IsConjugateSelfDualHT.two_mul_global_sum_eq`,
  `IsConjugateSelfDualHT.two_mul_local_sum_eq_of_conj_eq`,
  `IsConjugateSelfDualHT.even_dim_mul_weight_of_conj_eq`,
  `IsConjugateSelfDualHT.even_weight_of_odd_dim`,
  `IsConjugateSelfDualHT.oddMidIndex_eq_ediv_two_of_conj_eq`,
  `IsConjugateSelfDualHT.even_dim_of_odd_weight`
- `cyclotomicCMSign`, `even_iff_cyclotomicCMSign_zero_eq_one`,
  `odd_iff_cyclotomicCMSign_zero_eq_neg_one`, `cht_canonical_sign_eq_neg_one_iff`,
  `blggt_odd_dim_cyclotomic_twist_necessity`
- `IsCHTDominantWeight`, `chtWeightToHT`, `htToCHTWeight`,
  `chtDominantWeightEquivRegularHT`, `chtDominantProfileEquivRegularHT`,
  `chtProfileToHT_isConjugateSelfDualHT_iff`
- `standardCHTProfile`, `modularFormHTProfile`, `ellipticCurveHTProfile`,
  `ramanujanDeltaHTProfile`, `cmHeckeCharHTProfile`,
  `exists_nonparallel_cm_odd_dim_odd_purity`,
  `exists_monotone_same_support_ne_dualTwist`
-/

@[expose] public section

namespace GaloisRepresentations.BellaicheSignDichotomy.HodgeTateParity

/-!
## 1. CM Place Involutions and Fixed-Point-Free Embedding Cardinality
-/

/-- An involutive permutation on a field-embedding index type `ι`, modeling the action
$\tau \mapsto \tau \circ c$ of complex conjugation on $\mathrm{Hom}(E, \overline{\mathbb{Q}}_\ell)$
for a totally real or CM number field $E$. -/
@[ext]
structure CMPlaceInvolution (ι : Type*) where
  /-- The complex-conjugation permutation on the embedding index type `ι`. -/
  conj : Equiv.Perm ι
  /-- Complex conjugation on embeddings is an involution. -/
  conj_involutive : Function.Involutive conj

namespace CMPlaceInvolution

section General

variable {ι : Type*} (I : CMPlaceInvolution ι)

/-- Applying `I.conj` twice returns the original embedding index. -/
@[scoped simp]
theorem conj_apply_conj (τ : ι) : I.conj (I.conj τ) = τ :=
  I.conj_involutive τ

/-- The inverse of `I.conj` as a permutation is `I.conj` itself. -/
@[scoped simp]
theorem conj_symm_eq : I.conj.symm = I.conj := by
  ext τ
  exact I.conj.symm_apply_eq.mpr (I.conj_apply_conj τ).symm

/-- Conjugation moves `τ` to `σ` if and only if it moves `σ` to `τ`. -/
theorem conj_eq_iff (τ σ : ι) : I.conj τ = σ ↔ τ = I.conj σ := by
  constructor
  · intro h
    rw [← h, I.conj_apply_conj]
  · intro h
    rw [h, I.conj_apply_conj]

/-- Reindexing a finite sum over `ι` by `I.conj` leaves the sum unchanged. -/
theorem sum_comp_conj {M : Type*} [AddCommMonoid M] [Fintype ι] (g : ι → M) :
    (∑ τ : ι, g (I.conj τ)) = ∑ τ : ι, g τ :=
  Equiv.sum_comp I.conj g

/-- A `CMPlaceInvolution` is CM fixed-point-free when complex conjugation fixes no embedding
$\tau \in \mathrm{Hom}(E, \overline{\mathbb{Q}}_\ell)$, as holds for every CM field $E$. -/
def IsCMFixedPointFree (I : CMPlaceInvolution ι) : Prop :=
  ∀ τ : ι, I.conj τ ≠ τ

/-- Every conjugation orbit `{τ, I.conj τ}` of a fixed-point-free involution has size `2`. -/
theorem IsCMFixedPointFree.card_orbit_pair {I : CMPlaceInvolution ι} [DecidableEq ι]
    (hFPF : I.IsCMFixedPointFree) (τ : ι) :
    ({τ, I.conj τ} : Finset ι).card = 2 :=
  Finset.card_pair (hFPF τ).symm

private lemma even_card_of_conj_invariant_aux {I : CMPlaceInvolution ι}
    (hFPF : I.IsCMFixedPointFree) :
    ∀ (k : ℕ) (s : Finset ι), s.card = k → (∀ x ∈ s, I.conj x ∈ s) → Even k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hcard hstab
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [Finset.card_empty] at hcard
      subst hcard
      exact Even.zero
    · let y : ι := I.conj x
      have hy : y ∈ s := hstab x hx
      have hne : y ≠ x := hFPF x
      let s' : Finset ι := (s.erase x).erase y
      have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hy⟩
      have hc1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      have hc2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hy_er
      have hk_eq : k = s'.card + 2 := by omega
      have hlt : s'.card < k := by omega
      have hstab' : ∀ z ∈ s', I.conj z ∈ s' := by
        intro z hz
        have hz1 : z ≠ y ∧ z ∈ s.erase x := Finset.mem_erase.mp hz
        have hz2 : z ≠ x ∧ z ∈ s := Finset.mem_erase.mp hz1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hstab z hz2.2⟩⟩
        · intro hcz
          apply hz2.1
          calc
            z = I.conj (I.conj z) := (I.conj_apply_conj z).symm
            _ = I.conj y := by rw [hcz]
            _ = x := I.conj_apply_conj x
        · intro hcz
          apply hz1.1
          calc
            z = I.conj (I.conj z) := (I.conj_apply_conj z).symm
            _ = I.conj x := by rw [hcz]
            _ = y := rfl
      have hev' : Even s'.card := ih s'.card hlt s' rfl hstab'
      rw [hk_eq]
      exact hev'.add (by decide : Even 2)

/-- Every `Finset` invariant under a fixed-point-free `CMPlaceInvolution` has even cardinality. -/
theorem even_card_finset_of_isCMFixedPointFree {I : CMPlaceInvolution ι}
    (hFPF : I.IsCMFixedPointFree) (s : Finset ι) (hstab : ∀ x ∈ s, I.conj x ∈ s) :
    Even s.card :=
  even_card_of_conj_invariant_aux hFPF s.card s rfl hstab

/-- A finite type `ι` equipped with a fixed-point-free `CMPlaceInvolution` has even cardinality,
reflecting the fact that $[E : \mathbb{Q}] = 2 [F^+ : \mathbb{Q}]$ is even for every CM field. -/
theorem even_card_of_isCMFixedPointFree {I : CMPlaceInvolution ι} [Fintype ι]
    (hFPF : I.IsCMFixedPointFree) :
    Even (Fintype.card ι) := by
  have huniv : Even (Finset.univ : Finset ι).card :=
    I.even_card_finset_of_isCMFixedPointFree hFPF Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  simpa only [Finset.card_univ] using huniv

/-- Integer-cast parity of `Fintype.card ι` under a fixed-point-free `CMPlaceInvolution`. -/
theorem even_intCast_card_of_isCMFixedPointFree {I : CMPlaceInvolution ι} [Fintype ι]
    (hFPF : I.IsCMFixedPointFree) :
    Even (Fintype.card ι : ℤ) := by
  obtain ⟨d, hd⟩ := I.even_card_of_isCMFixedPointFree hFPF
  exact ⟨(d : ℤ), by omega⟩

/-- Under `IsCMFixedPointFree`, `Fintype.card ι` equals twice the half-degree
`Fintype.card ι / 2`. -/
theorem two_mul_half_card_of_isCMFixedPointFree {I : CMPlaceInvolution ι} [Fintype ι]
    (hFPF : I.IsCMFixedPointFree) :
    2 * (Fintype.card ι / 2) = Fintype.card ι := by
  obtain ⟨d, hd⟩ := I.even_card_of_isCMFixedPointFree hFPF
  omega

/-- Trivial (totally real) `CMPlaceInvolution` acting as the identity on `ι`. -/
def refl (ι : Type*) : CMPlaceInvolution ι where
  conj := Equiv.refl ι
  conj_involutive := fun _ ↦ rfl

@[scoped simp]
theorem refl_conj_apply (ι : Type*) (τ : ι) : (CMPlaceInvolution.refl ι).conj τ = τ := rfl

/-- Default trivial `CMPlaceInvolution` on `ι` given by `CMPlaceInvolution.refl ι`. -/
scoped instance instInhabitedCMPlaceInvolution (ι : Type*) : Inhabited (CMPlaceInvolution ι) :=
  ⟨CMPlaceInvolution.refl ι⟩

end General

end CMPlaceInvolution

open scoped CMPlaceInvolution

/-- Concrete totally real place involution on `Unit` (modeling $\mathbb{Q}$ at a real place). -/
def unitRealInvolution : CMPlaceInvolution Unit := CMPlaceInvolution.refl Unit

/-- The trivial real involution on `Unit` is not CM fixed-point-free. -/
theorem not_isCMFixedPointFree_unitRealInvolution : ¬ unitRealInvolution.IsCMFixedPointFree :=
  fun hFPF ↦ hFPF () rfl

/-- Canonical quadratic-CM place involution on `Bool` via boolean negation. -/
def boolCMInvolution : CMPlaceInvolution Bool where
  conj := { toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  conj_involutive := Bool.not_not

@[scoped simp]
theorem boolCMInvolution_conj_apply (b : Bool) : boolCMInvolution.conj b = !b := rfl

/-- `boolCMInvolution` is a concrete `0`-hypothesis producer of `IsCMFixedPointFree`. -/
theorem boolCMInvolution_isCMFixedPointFree :
    CMPlaceInvolution.IsCMFixedPointFree boolCMInvolution := by
  intro b
  cases b
  · decide
  · decide

/-- Canonical fixed-point-free CM place involution on `Fin 2` swapping `0` and `1`. -/
def finTwoCMInvolution : CMPlaceInvolution (Fin 2) where
  conj := Equiv.swap 0 1
  conj_involutive := Equiv.swap_apply_self 0 1

/-- `finTwoCMInvolution` is a second concrete `0`-hypothesis producer of `IsCMFixedPointFree`. -/
theorem finTwoCMInvolution_isCMFixedPointFree :
    CMPlaceInvolution.IsCMFixedPointFree finTwoCMInvolution := by
  intro i
  fin_cases i
  · decide
  · decide

/-- Product CM involution on `α × Bool` acting trivially on `α` and flipping `Bool`. -/
def prodSwapCMInvolution (α : Type*) : CMPlaceInvolution (α × Bool) where
  conj :=
    { toFun := fun p ↦ (p.1, !p.2), invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  conj_involutive := fun ⟨_, _⟩ ↦ by simp

@[scoped simp]
theorem prodSwapCMInvolution_conj_apply {α : Type*} (a : α) (b : Bool) :
    (prodSwapCMInvolution α).conj (a, b) = (a, !b) := rfl

/-- Every product CM sheet involution `prodSwapCMInvolution α` is fixed-point-free. -/
theorem prodSwapCMInvolution_isCMFixedPointFree (α : Type*) :
    (prodSwapCMInvolution α).IsCMFixedPointFree := by
  intro ⟨_, b⟩ h
  have hb : (!b) = b := congrArg Prod.snd h
  cases b
  · exact Bool.false_ne_true hb.symm
  · exact Bool.false_ne_true hb

/-- Concrete degree-$4$ CM place involution on `Fin 2 × Bool` (quartic CM field). -/
def quarticCMInvolution : CMPlaceInvolution (Fin 2 × Bool) := prodSwapCMInvolution (Fin 2)

/-- `quarticCMInvolution` is a third concrete `0`-hypothesis producer of `IsCMFixedPointFree`. -/
theorem quarticCMInvolution_isCMFixedPointFree :
    CMPlaceInvolution.IsCMFixedPointFree quarticCMInvolution :=
  prodSwapCMInvolution_isCMFixedPointFree (Fin 2)

/-!
## 2. Labeled Hodge–Tate Profiles, Regularity, Discrete Gaps, and Dual Twists
-/

/-- A labeled Hodge–Tate weight profile of dimension `n` over an embedding index type `ι`,
assigning to each embedding `τ : ι` an `n`-tuple of integer Hodge–Tate weights `Fin n → ℤ`. -/
abbrev HodgeTateProfile (ι : Type*) (n : ℕ) : Type _ :=
  ι → Fin n → ℤ

/-- A labeled Hodge–Tate profile `h` is regular (`IsRegularHT`) when for every embedding `τ : ι`,
its `n` integer Hodge–Tate weights are presented in strictly increasing order
$h_\tau(0) < h_\tau(1) < \dots < h_\tau(n - 1)$. -/
def IsRegularHT {ι : Type*} {n : ℕ} (h : HodgeTateProfile ι n) : Prop :=
  ∀ τ : ι, StrictMono (h τ)

/-- Every regular Hodge–Tate profile assigns pairwise distinct weights at each embedding `τ`. -/
theorem IsRegularHT.injective {ι : Type*} {n : ℕ} {h : HodgeTateProfile ι n}
    (hreg : IsRegularHT h) (τ : ι) : Function.Injective (h τ) :=
  (hreg τ).injective

private lemma strictMono_int_gap_aux {n : ℕ} {f : Fin n → ℤ} (hf : StrictMono f) :
    ∀ (d : ℕ) (i j : Fin n), j.1 - i.1 = d → i ≤ j →
      f i + ((j.1 : ℤ) - (i.1 : ℤ)) ≤ f j := by
  intro d
  induction d with
  | zero =>
    intro i j hd hij
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    simp
  | succ d ih =>
    intro i j hd hij
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    have hij' : i ≤ j' := by
      change i.1 ≤ j.1 - 1
      omega
    have hd' : j'.1 - i.1 = d := by
      change (j.1 - 1) - i.1 = d
      omega
    have hstep_lt : j' < j := by
      change j.1 - 1 < j.1
      omega
    have hf_lt : f j' < f j := hf hstep_lt
    have hf_prev : f i + ((j'.1 : ℤ) - (i.1 : ℤ)) ≤ f j' := ih i j' hd' hij'
    have hj'_cast : (j'.1 : ℤ) = (j.1 : ℤ) - 1 := by
      change ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1
      omega
    omega

/-- Discrete integrality gap bound: any strictly increasing tuple `f : Fin n → ℤ` grows by at
least `j - i` between indices `i ≤ j`. -/
theorem strictMono_int_add_sub_le {n : ℕ} {f : Fin n → ℤ}
    (hf : StrictMono f) {i j : Fin n} (hij : i ≤ j) :
    f i + ((j.1 : ℤ) - (i.1 : ℤ)) ≤ f j :=
  strictMono_int_gap_aux hf (j.1 - i.1) i j rfl hij

/-- Fundamental characterization of integer strict monotonicity on `Fin n`: `f : Fin n → ℤ` is
strictly increasing if and only if the shifted tuple `i ↦ f i - i` is weakly increasing. -/
theorem strictMono_iff_monotone_sub_val {n : ℕ} (f : Fin n → ℤ) :
    StrictMono f ↔ Monotone (fun i : Fin n ↦ f i - (i.1 : ℤ)) := by
  constructor
  · intro hf i j hij
    dsimp only
    have hgap : f i + ((j.1 : ℤ) - (i.1 : ℤ)) ≤ f j := strictMono_int_add_sub_le hf hij
    omega
  · intro hmono i j hij
    have hle : f i - (i.1 : ℤ) ≤ f j - (j.1 : ℤ) := hmono (le_of_lt hij)
    have hij_val : (i.1 : ℤ) < (j.1 : ℤ) := Nat.cast_lt.mpr hij
    omega

/-- Weight-spread lower bound for regular Hodge–Tate profiles on `Fin (m + 1)`: the gap between
the largest and smallest Hodge–Tate weights at any embedding `τ` is at least `m`. -/
theorem IsRegularHT.spread_ge_last {ι : Type*} {m : ℕ} {h : HodgeTateProfile ι (m + 1)}
    (hreg : IsRegularHT h) (τ : ι) :
    (m : ℤ) ≤ h τ (Fin.last m) - h τ 0 := by
  have hgap := strictMono_int_add_sub_le (hreg τ) (Fin.zero_le (Fin.last m))
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_last] at hgap
  omega

/-- The dual-twist Hodge–Tate profile of purity weight `w : ℤ`, modeling the ordered Hodge–Tate
weights of the contragredient twist $\rho^\vee(w)$ via order-reversing reflection `Fin.rev`. -/
def dualTwistHT {ι : Type*} {n : ℕ} (w : ℤ) (h : HodgeTateProfile ι n)
    (τ : ι) (i : Fin n) : ℤ :=
  w - h τ (Fin.rev i)

@[simp]
theorem dualTwistHT_apply {ι : Type*} {n : ℕ} (w : ℤ) (h : HodgeTateProfile ι n)
    (τ : ι) (i : Fin n) : dualTwistHT w h τ i = w - h τ (Fin.rev i) := rfl

/-- `dualTwistHT w` is strictly involutive: dual-twisting twice with the same purity weight `w`
recovers the original profile `h` identically. -/
@[simp]
theorem dualTwistHT_dualTwistHT {ι : Type*} {n : ℕ} (w : ℤ) (h : HodgeTateProfile ι n) :
    dualTwistHT w (dualTwistHT w h) = h := by
  ext τ i
  simp only [dualTwistHT_apply, Fin.rev_rev, sub_sub_cancel]

/-- Strict monotonicity is preserved under order-reversed subtraction `i ↦ w - f (Fin.rev i)`. -/
theorem strictMono_sub_comp_rev {n : ℕ} (w : ℤ) {f : Fin n → ℤ} (hf : StrictMono f) :
    StrictMono (fun i : Fin n ↦ w - f (Fin.rev i)) :=
  fun _ _ hij ↦ sub_lt_sub_left (hf (Fin.rev_lt_rev.mpr hij)) w

/-- Dual-twisting by any integer weight `w` preserves regularity of Hodge–Tate profiles. -/
theorem IsRegularHT.dualTwist {ι : Type*} {n : ℕ} {h : HodgeTateProfile ι n}
    (w : ℤ) (hreg : IsRegularHT h) : IsRegularHT (dualTwistHT w h) :=
  fun τ ↦ strictMono_sub_comp_rev w (hreg τ)

/-- `dualTwistHT w h` is regular if and only if `h` is regular. -/
@[simp]
theorem isRegularHT_dualTwistHT_iff {ι : Type*} {n : ℕ} (w : ℤ) (h : HodgeTateProfile ι n) :
    IsRegularHT (dualTwistHT w h) ↔ IsRegularHT h := by
  constructor
  · intro hreg
    have h2 : IsRegularHT (dualTwistHT w (dualTwistHT w h)) := hreg.dualTwist w
    simpa only [dualTwistHT_dualTwistHT] using h2
  · exact fun hreg ↦ hreg.dualTwist w

/-- Uniform Tate twist shifting all labeled Hodge–Tate weights by an integer `c : ℤ`
(corresponding to $\rho \otimes \varepsilon_\ell^{-c}$). -/
def tateTwistHT {ι : Type*} {n : ℕ} (c : ℤ) (h : HodgeTateProfile ι n)
    (τ : ι) (i : Fin n) : ℤ :=
  h τ i + c

@[simp]
theorem tateTwistHT_apply {ι : Type*} {n : ℕ} (c : ℤ) (h : HodgeTateProfile ι n)
    (τ : ι) (i : Fin n) : tateTwistHT c h τ i = h τ i + c := rfl

/-- Uniform Tate twisting preserves Hodge–Tate regularity. -/
@[simp]
theorem isRegularHT_tateTwistHT_iff {ι : Type*} {n : ℕ} (c : ℤ) (h : HodgeTateProfile ι n) :
    IsRegularHT (tateTwistHT c h) ↔ IsRegularHT h := by
  constructor
  · intro hreg τ i j hij
    have hlt : h τ i + c < h τ j + c := hreg τ hij
    omega
  · intro hreg τ i j hij
    have hlt : h τ i < h τ j := hreg τ hij
    simp only [tateTwistHT_apply]
    omega

/-- Compatibility of `dualTwistHT` and `tateTwistHT`: shifting weights by `c` shifts the dual
purity weight from `w` to `w + 2 * c`. -/
theorem dualTwistHT_tateTwistHT {ι : Type*} {n : ℕ} (w c : ℤ) (h : HodgeTateProfile ι n) :
    dualTwistHT (w + 2 * c) (tateTwistHT c h) = tateTwistHT c (dualTwistHT w h) := by
  ext τ i
  simp only [dualTwistHT_apply, tateTwistHT_apply]
  omega

/-!
## 3. Multiset-to-Pointwise Rigidity and Conjugate-Self-Dual Reflection Law
-/

/-- The labeled Hodge–Tate multiset $\mathrm{HT}(f)$ associated to an `n`-tuple `f : Fin n → ℤ`. -/
def htMultiset {n : ℕ} (f : Fin n → ℤ) : Multiset ℤ :=
  Finset.univ.val.map f

@[simp]
theorem htMultiset_apply {n : ℕ} (f : Fin n → ℤ) : htMultiset f = Finset.univ.val.map f := rfl

/-- The Hodge–Tate multiset of an `n`-tuple has cardinality `n`. -/
theorem card_htMultiset {n : ℕ} (f : Fin n → ℤ) : (htMultiset f).card = n := by
  simp [htMultiset]

/-- For a regular Hodge–Tate profile, the weight multiset at every embedding is duplicate-free. -/
theorem IsRegularHT.nodup_htMultiset {ι : Type*} {n : ℕ} {h : HodgeTateProfile ι n}
    (hreg : IsRegularHT h) (τ : ι) : (htMultiset (h τ)).Nodup :=
  Finset.univ.nodup.map (hreg.injective τ)

/-- Reindexing `Finset.univ.val` by `Fin.revPerm` leaves any mapped multiset unchanged. -/
theorem multiset_map_comp_rev {n : ℕ} {α : Type*} (g : Fin n → α) :
    Finset.univ.val.map (fun i : Fin n ↦ g (Fin.rev i)) = Finset.univ.val.map g := by
  have hval : Finset.univ.val.map (Fin.revPerm (n := n)) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := n)))
  calc
    Finset.univ.val.map (fun i : Fin n ↦ g (Fin.rev i)) =
        (Finset.univ.val.map (Fin.revPerm (n := n))).map g := by
      rw [Multiset.map_map]
      rfl
    _ = Finset.univ.val.map g := by rw [hval]

/-- The Hodge–Tate multiset of `dualTwistHT w h τ` equals `{w - x | x ∈ HT_τ(h)}` with
multiplicities. -/
theorem multiset_map_dualTwistHT_eq {ι : Type*} {n : ℕ} (w : ℤ)
    (h : HodgeTateProfile ι n) (τ : ι) :
    Finset.univ.val.map (dualTwistHT w h τ) =
      (Finset.univ.val.map (h τ)).map (fun x : ℤ ↦ w - x) := by
  calc
    Finset.univ.val.map (dualTwistHT w h τ) =
        Finset.univ.val.map (fun i : Fin n ↦ w - h τ i) :=
      multiset_map_comp_rev (fun i : Fin n ↦ w - h τ i)
    _ = (Finset.univ.val.map (h τ)).map (fun x : ℤ ↦ w - x) := by
      rw [Multiset.map_map]
      rfl

/-- Underlying weight-support `Finset` identity for `dualTwistHT w h τ`. -/
theorem finset_image_dualTwistHT_eq {ι : Type*} {n : ℕ} (w : ℤ)
    (h : HodgeTateProfile ι n) (τ : ι) :
    Finset.univ.image (dualTwistHT w h τ) =
      (Finset.univ.image (h τ)).image (fun x : ℤ ↦ w - x) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, dualTwistHT_apply, exists_exists_eq_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.rev i, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.rev j, by rw [Fin.rev_rev]⟩

private lemma monotone_le_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℤ}
    (hf : Monotone f) (hg : Monotone g)
    (hm : Finset.univ.val.map f = Finset.univ.val.map g) (i : Fin n) : f i ≤ g i := by
  by_contra hnotle
  have hlt : g i < f i := lt_of_not_ge hnotle
  have hcnt : Multiset.countP (fun z : ℤ ↦ z ≤ g i) (Finset.univ.val.map f) =
      Multiset.countP (fun z : ℤ ↦ z ≤ g i) (Finset.univ.val.map g) := by rw [hm]
  rw [Multiset.countP_map, Multiset.countP_map] at hcnt
  have hcard_eq : (Finset.univ.filter (fun k : Fin n ↦ f k ≤ g i)).card =
      (Finset.univ.filter (fun k : Fin n ↦ g k ≤ g i)).card := hcnt
  have hsub1 : Finset.univ.filter (fun k : Fin n ↦ f k ≤ g i) ⊆
      Finset.univ.filter (fun k : Fin n ↦ k < i) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hge
    have hfik : f i ≤ f k := hf (not_lt.mp hge)
    omega
  have hsub2 : Finset.univ.filter (fun k : Fin n ↦ k ≤ i) ⊆
      Finset.univ.filter (fun k : Fin n ↦ g k ≤ g i) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hg hk
  have hssub : Finset.univ.filter (fun k : Fin n ↦ k < i) ⊂
      Finset.univ.filter (fun k : Fin n ↦ k ≤ i) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp, by simp⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact le_of_lt hk
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_lt_card hssub
  have hc3 := Finset.card_le_card hsub2
  omega

/-- Multiset-to-pointwise rigidity for weakly increasing integer tuples. -/
theorem monotone_eq_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℤ} (hf : Monotone f)
    (hg : Monotone g) (hm : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  funext i
  exact le_antisymm (monotone_le_of_multiset_map_eq hf hg hm i)
    (monotone_le_of_multiset_map_eq hg hf hm.symm i)

/-- Multiset-to-pointwise rigidity for regular Hodge–Tate weight tuples. -/
theorem strictMono_eq_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℤ} (hf : StrictMono f)
    (hg : StrictMono g) (hm : Finset.univ.val.map f = Finset.univ.val.map g) : f = g :=
  monotone_eq_of_multiset_map_eq hf.monotone hg.monotone hm

/-- Support-set (`Finset.image`) rigidity for strictly increasing tuples: if `f, g : Fin n → ℤ`
are both `StrictMono` and have the same underlying weight set without multiplicity, then `f = g`.
Unlike `monotone_eq_of_multiset_map_eq`, this fails if `StrictMono` is weakened to `Monotone`
(see `exists_monotone_same_support_ne_dualTwist`). -/
theorem strictMono_eq_of_finset_image_eq {n : ℕ} {f g : Fin n → ℤ}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) :
    f = g := by
  have hval : (Finset.univ.image f).val = (Finset.univ.image g).val :=
    congrArg Finset.val him
  rw [Finset.image_val_of_injOn hf.injective.injOn,
    Finset.image_val_of_injOn hg.injective.injOn] at hval
  exact strictMono_eq_of_multiset_map_eq hf hg hval

/-- Pointwise conjugate-self-dual Hodge–Tate reflection law of purity weight `w : ℤ` relative to
a `CMPlaceInvolution` `I`: for every embedding `τ : ι` and index `i : Fin n`,
$h_{\tau \circ c}(i) + h_\tau(n - 1 - i) = w$. -/
def IsConjugateSelfDualHT {ι : Type*} {n : ℕ} (I : CMPlaceInvolution ι)
    (w : ℤ) (h : HodgeTateProfile ι n) : Prop :=
  ∀ (τ : ι) (i : Fin n), h (I.conj τ) i + h τ (Fin.rev i) = w

/-- Symmetric form of conjugate-self-duality obtained by substituting `I.conj τ` for `τ`. -/
theorem IsConjugateSelfDualHT.add_conj_rev {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) (τ : ι) (i : Fin n) :
    h τ i + h (I.conj τ) (Fin.rev i) = w := by
  simpa only [I.conj_apply_conj] using hcsd (I.conj τ) i

/-- Pointwise conjugate-self-duality is equivalent to `h (I.conj τ) = dualTwistHT w h τ` for
every embedding `τ`. -/
theorem isConjugateSelfDualHT_iff_eq_dualTwistHT {ι : Type*} {n : ℕ}
    (I : CMPlaceInvolution ι) (w : ℤ) (h : HodgeTateProfile ι n) :
    IsConjugateSelfDualHT I w h ↔ ∀ τ : ι, h (I.conj τ) = dualTwistHT w h τ := by
  constructor
  · intro hcsd τ
    funext i
    have hsum : h (I.conj τ) i + h τ (Fin.rev i) = w := hcsd τ i
    simp only [dualTwistHT_apply]
    omega
  · intro heq τ i
    have hi : h (I.conj τ) i = w - h τ (Fin.rev i) := congrFun (heq τ) i
    omega

/-- `IsConjugateSelfDualHT` is preserved under `dualTwistHT w`. -/
theorem IsConjugateSelfDualHT.dualTwist {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) :
    IsConjugateSelfDualHT I w (dualTwistHT w h) := by
  intro τ i
  simp only [dualTwistHT_apply, Fin.rev_rev]
  have hsymm : h τ i + h (I.conj τ) (Fin.rev i) = w := hcsd.add_conj_rev τ i
  omega

/-- Tate-twisting a conjugate-self-dual profile of weight `w` by `c` produces a
conjugate-self-dual profile of purity weight `w + 2 * c`. -/
theorem IsConjugateSelfDualHT.tateTwist {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (c : ℤ) (hcsd : IsConjugateSelfDualHT I w h) :
    IsConjugateSelfDualHT I (w + 2 * c) (tateTwistHT c h) := by
  intro τ i
  simp only [tateTwistHT_apply]
  have hbase : h (I.conj τ) i + h τ (Fin.rev i) = w := hcsd τ i
  omega

/-- When `ι` is nonempty and `0 < n`, the purity weight `w` of a conjugate-self-dual Hodge–Tate
profile is uniquely determined by `h` and `I`. -/
theorem IsConjugateSelfDualHT.purity_weight_unique {ι : Type*} [Nonempty ι] {n : ℕ}
    (hn : 0 < n) {I : CMPlaceInvolution ι} {w₁ w₂ : ℤ} {h : HodgeTateProfile ι n}
    (h₁ : IsConjugateSelfDualHT I w₁ h) (h₂ : IsConjugateSelfDualHT I w₂ h) :
    w₁ = w₂ := by
  obtain ⟨τ⟩ := ‹Nonempty ι›
  exact (h₁ τ ⟨0, hn⟩).symm.trans (h₂ τ ⟨0, hn⟩)

/-- Local multiset-to-pointwise reflection equivalence at a single embedding `τ` for regular
profiles. -/
theorem IsRegularHT.multiset_eq_dualTwist_iff_pointwise {ι : Type*} {n : ℕ}
    (I : CMPlaceInvolution ι) (w : ℤ) {h : HodgeTateProfile ι n}
    (hreg : IsRegularHT h) (τ : ι) :
    Finset.univ.val.map (h (I.conj τ)) =
      (Finset.univ.val.map (h τ)).map (fun x : ℤ ↦ w - x) ↔
      ∀ i : Fin n, h (I.conj τ) i + h τ (Fin.rev i) = w := by
  rw [← multiset_map_dualTwistHT_eq w h τ]
  constructor
  · intro hm i
    have hfun : h (I.conj τ) = dualTwistHT w h τ :=
      strictMono_eq_of_multiset_map_eq (hreg (I.conj τ)) ((hreg.dualTwist w) τ) hm
    have hi : h (I.conj τ) i = w - h τ (Fin.rev i) := congrFun hfun i
    omega
  · intro hpt
    have hfun : h (I.conj τ) = dualTwistHT w h τ := by
      funext i
      have hi : h (I.conj τ) i + h τ (Fin.rev i) = w := hpt i
      simp only [dualTwistHT_apply]
      omega
    rw [hfun]

/-- Global multiset-to-pointwise reflection theorem (BLGGT 2014, §2.1): for any regular labeled
Hodge–Tate profile `h`, multiset equality $\mathrm{HT}_{\tau \circ c}(\rho) = \{w - x \mid x \in
\mathrm{HT}_\tau(\rho)\}$ across all embeddings `τ : ι` is equivalent to the exact pointwise
reflection identity `IsConjugateSelfDualHT I w h`. -/
theorem IsRegularHT.forall_multiset_eq_iff_isConjugateSelfDualHT {ι : Type*} {n : ℕ}
    (I : CMPlaceInvolution ι) (w : ℤ) {h : HodgeTateProfile ι n}
    (hreg : IsRegularHT h) :
    (∀ τ : ι,
        Finset.univ.val.map (h (I.conj τ)) =
          (Finset.univ.val.map (h τ)).map (fun x : ℤ ↦ w - x)) ↔
      IsConjugateSelfDualHT I w h :=
  forall_congr' (fun τ ↦ hreg.multiset_eq_dualTwist_iff_pointwise I w τ)

/-- Support-set (`Finset.image`) version of the reflection equivalence for regular profiles:
equality of the underlying Hodge–Tate weight sets without multiplicity is already equivalent to
`IsConjugateSelfDualHT I w h`. -/
theorem IsRegularHT.forall_finset_image_eq_iff_isConjugateSelfDualHT {ι : Type*} {n : ℕ}
    (I : CMPlaceInvolution ι) (w : ℤ) {h : HodgeTateProfile ι n}
    (hreg : IsRegularHT h) :
    (∀ τ : ι,
        Finset.univ.image (h (I.conj τ)) =
          (Finset.univ.image (h τ)).image (fun x : ℤ ↦ w - x)) ↔
      IsConjugateSelfDualHT I w h := by
  rw [isConjugateSelfDualHT_iff_eq_dualTwistHT]
  refine forall_congr' (fun τ ↦ ?_)
  rw [← finset_image_dualTwistHT_eq w h τ]
  constructor
  · exact strictMono_eq_of_finset_image_eq (hreg (I.conj τ)) ((hreg.dualTwist w) τ)
  · intro heq
    rw [heq]

/-!
## 4. Global and Local Weight-Sum Laws and the Parity Dichotomy
-/

/-- Conjugate-pair weight-sum law: for any conjugate-self-dual profile of purity weight `w`,
the sum of weights at `I.conj τ` plus the sum of weights at `τ` equals `n * w`. -/
theorem IsConjugateSelfDualHT.sum_conj_add_sum {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) (τ : ι) :
    (∑ i : Fin n, h (I.conj τ) i) + (∑ i : Fin n, h τ i) = (n : ℤ) * w := by
  have hrev_sum : (∑ i : Fin n, h τ (Fin.rev i)) = ∑ i : Fin n, h τ i :=
    Equiv.sum_comp Fin.revPerm (h τ)
  calc
    (∑ i : Fin n, h (I.conj τ) i) + (∑ i : Fin n, h τ i) =
        (∑ i : Fin n, h (I.conj τ) i) + (∑ i : Fin n, h τ (Fin.rev i)) := by rw [hrev_sum]
    _ = ∑ i : Fin n, (h (I.conj τ) i + h τ (Fin.rev i)) := (Finset.sum_add_distrib).symm
    _ = ∑ _i : Fin n, w := Finset.sum_congr rfl (fun i _ ↦ hcsd τ i)
    _ = (n : ℤ) * w := by simp [Finset.sum_const]

/-- Global Hodge–Tate weight-sum law: on any finite embedding set `ι`, twice the total weight sum
over all `(τ, i)` equals `|ι| * n * w`. -/
theorem IsConjugateSelfDualHT.two_mul_global_sum_eq {ι : Type*} [Fintype ι] {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) :
    2 * ∑ τ : ι, ∑ i : Fin n, h τ i = (Fintype.card ι : ℤ) * (n : ℤ) * w := by
  calc
    2 * ∑ τ : ι, ∑ i : Fin n, h τ i =
        (∑ τ : ι, ∑ i : Fin n, h (I.conj τ) i) + (∑ τ : ι, ∑ i : Fin n, h τ i) := by
      rw [two_mul, I.sum_comp_conj (fun τ : ι ↦ ∑ i : Fin n, h τ i)]
    _ = ∑ τ : ι, ((∑ i : Fin n, h (I.conj τ) i) + (∑ i : Fin n, h τ i)) :=
      (Finset.sum_add_distrib).symm
    _ = ∑ _τ : ι, (n : ℤ) * w := Finset.sum_congr rfl (fun τ _ ↦ hcsd.sum_conj_add_sum τ)
    _ = (Fintype.card ι : ℤ) * (n : ℤ) * w := by simp [Finset.sum_const, mul_assoc]

/-- Over a fixed-point-free CM involution (`|ι| = 2 d`), the global weight sum equals `d * n * w`
without imposing any parity restriction on `n * w` when the profile is non-parallel. -/
theorem IsConjugateSelfDualHT.global_sum_eq_half_card_mul {ι : Type*} [Fintype ι] {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hFPF : I.IsCMFixedPointFree) (hcsd : IsConjugateSelfDualHT I w h) :
    (∑ τ : ι, ∑ i : Fin n, h τ i) = ((Fintype.card ι / 2 : ℕ) : ℤ) * (n : ℤ) * w := by
  have htwo := hcsd.two_mul_global_sum_eq
  have hcard : 2 * (Fintype.card ι / 2) = Fintype.card ι :=
    I.two_mul_half_card_of_isCMFixedPointFree hFPF
  have hcard_z : (2 : ℤ) * ((Fintype.card ι / 2 : ℕ) : ℤ) = (Fintype.card ι : ℤ) := by
    exact_mod_cast hcard
  rw [← hcard_z] at htwo
  have hmul :
      (2 : ℤ) * ∑ τ : ι, ∑ i : Fin n, h τ i =
        (2 : ℤ) * (((Fintype.card ι / 2 : ℕ) : ℤ) * (n : ℤ) * w) := by
    calc
      (2 : ℤ) * ∑ τ : ι, ∑ i : Fin n, h τ i =
          (2 : ℤ) * ((Fintype.card ι / 2 : ℕ) : ℤ) * (n : ℤ) * w := htwo
      _ = (2 : ℤ) * (((Fintype.card ι / 2 : ℕ) : ℤ) * (n : ℤ) * w) := by ring
  exact mul_left_cancel₀ two_ne_zero hmul

/-- A labeled Hodge–Tate profile is parallel (conjugate-invariant) relative to `I` if
`h (I.conj τ) = h τ` for every embedding `τ : ι`, as occurs for base changes from $F^+$ or
automorphic representations of parallel cohomological weight. -/
def IsParallelProfile {ι : Type*} {n : ℕ} (I : CMPlaceInvolution ι)
    (h : HodgeTateProfile ι n) : Prop :=
  ∀ τ : ι, h (I.conj τ) = h τ

/-- At any conjugate-invariant embedding `h (I.conj τ) = h τ`, conjugate-self-duality collapses
to the single-embedding self-reflection identity `h τ i + h τ (Fin.rev i) = w`. -/
theorem IsConjugateSelfDualHT.add_rev_eq_of_conj_eq {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) (i : Fin n) :
    h τ i + h τ (Fin.rev i) = w := by
  have h0 : h (I.conj τ) i + h τ (Fin.rev i) = w := hcsd τ i
  rwa [hpar] at h0

/-- Local sum parity law: at any conjugate-invariant embedding `h (I.conj τ) = h τ`, twice the
local Hodge–Tate weight sum equals `n * w`. -/
theorem IsConjugateSelfDualHT.two_mul_local_sum_eq_of_conj_eq {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) :
    2 * ∑ i : Fin n, h τ i = (n : ℤ) * w := by
  have hpair := hcsd.sum_conj_add_sum τ
  rw [hpar, ← two_mul] at hpair
  exact hpair

/-- Local sum parity corollary: at any conjugate-invariant embedding `h (I.conj τ) = h τ`, the
product `(n : ℤ) * w` is even. -/
theorem IsConjugateSelfDualHT.even_dim_mul_weight_of_conj_eq {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) :
    Even ((n : ℤ) * w) := by
  refine ⟨∑ i : Fin n, h τ i, ?_⟩
  have hsum := hcsd.two_mul_local_sum_eq_of_conj_eq hpar
  omega

/-- Exact fixed-point criterion for `Fin.rev` on `Fin n`: `Fin.rev i = i` holds if and only if
`2 * i + 1 = n`. -/
theorem fin_rev_eq_self_iff {n : ℕ} (i : Fin n) : Fin.rev i = i ↔ 2 * i.1 + 1 = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  have hi : i.1 < n := i.isLt
  omega

/-- In odd dimension `2 * m + 1`, the middle index `⟨m, _⟩` is fixed by `Fin.rev`. -/
theorem fin_rev_middle (m : ℕ) :
    Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ :=
  (fin_rev_eq_self_iff ⟨m, by omega⟩).mpr rfl

/-- The canonical middle index `⟨n / 2, _⟩ : Fin n` of an odd dimension `n`. -/
def oddMidIndex {n : ℕ} (hodd : Odd n) : Fin n :=
  ⟨n / 2, by
    obtain ⟨m, rfl⟩ := hodd
    omega⟩

@[scoped simp]
theorem val_oddMidIndex {n : ℕ} (hodd : Odd n) : (oddMidIndex hodd).1 = n / 2 := rfl

/-- `oddMidIndex hodd` is fixed by `Fin.rev`. -/
theorem rev_oddMidIndex {n : ℕ} (hodd : Odd n) : Fin.rev (oddMidIndex hodd) = oddMidIndex hodd := by
  rw [fin_rev_eq_self_iff, val_oddMidIndex]
  obtain ⟨m, rfl⟩ := hodd
  omega

/-- Concrete `0`-hypothesis evaluations of `oddMidIndex` at `n = 1` and `n = 3`. -/
theorem oddMidIndex_one_and_three :
    oddMidIndex (by decide : Odd 1) = (0 : Fin 1) ∧
      oddMidIndex (by decide : Odd 3) = (1 : Fin 3) := by
  refine ⟨rfl, ?_⟩
  ext
  decide

/-- Odd-dimension middle-weight pinning on `Fin (2 * m + 1)`: at any conjugate-invariant
embedding `h (I.conj τ) = h τ`, `2 * h τ ⟨m, _⟩ = w`, `Even w`, and `h τ ⟨m, _⟩ = w / 2`. -/
theorem IsConjugateSelfDualHT.middle_pinning_of_conj_eq {ι : Type*} {m : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι (2 * m + 1)}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) :
    2 * h τ ⟨m, by omega⟩ = w ∧ Even w ∧ h τ ⟨m, by omega⟩ = w / 2 := by
  have hmid := hcsd.add_rev_eq_of_conj_eq hpar ⟨m, by omega⟩
  rw [fin_rev_middle m, ← two_mul] at hmid
  exact ⟨hmid, ⟨h τ ⟨m, by omega⟩, by omega⟩, by omega⟩

/-- General odd-dimension middle-weight pinning (`Odd n`): `2 * h τ (oddMidIndex hodd) = w`. -/
theorem IsConjugateSelfDualHT.two_mul_oddMidIndex_eq_of_conj_eq {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) (hodd : Odd n) :
    2 * h τ (oddMidIndex hodd) = w := by
  have hmid := hcsd.add_rev_eq_of_conj_eq hpar (oddMidIndex hodd)
  rw [rev_oddMidIndex hodd, ← two_mul] at hmid
  exact hmid

/-- Odd-dimension even-purity theorem: if `Odd n` and `h (I.conj τ) = h τ` at some embedding `τ`,
then the purity weight `w` of any conjugate-self-dual profile `h` must be even. -/
theorem IsConjugateSelfDualHT.even_weight_of_odd_dim {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) (hodd : Odd n) :
    Even w := by
  have htwo := hcsd.two_mul_oddMidIndex_eq_of_conj_eq hpar hodd
  exact ⟨h τ (oddMidIndex hodd), by omega⟩

/-- Odd-dimension middle-weight pinning value (`Odd n`): `h τ (oddMidIndex hodd) = w / 2`. -/
theorem IsConjugateSelfDualHT.oddMidIndex_eq_ediv_two_of_conj_eq {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) (hodd : Odd n) :
    h τ (oddMidIndex hodd) = w / 2 := by
  have htwo := hcsd.two_mul_oddMidIndex_eq_of_conj_eq hpar hodd
  omega

/-- Contrapositive odd-purity obstruction: if `Odd w` and `h (I.conj τ) = h τ` at some embedding
`τ`, then the dimension `n` cannot be odd (`¬ Odd n`). -/
theorem IsConjugateSelfDualHT.not_odd_dim_of_odd_weight {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) (hw : Odd w) :
    ¬ Odd n :=
  fun hodd ↦ Int.not_even_iff_odd.mpr hw (hcsd.even_weight_of_odd_dim hpar hodd)

/-- Odd-purity even-dimension corollary: if `Odd w` and `h (I.conj τ) = h τ` at some embedding
`τ`, then `Even n`. -/
theorem IsConjugateSelfDualHT.even_dim_of_odd_weight {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I w h) {τ : ι} (hpar : h (I.conj τ) = h τ) (hw : Odd w) :
    Even n :=
  Nat.not_odd_iff_even.mp (hcsd.not_odd_dim_of_odd_weight hpar hw)

/-- Weight-$1$ and even-modular-weight ($w = 2 k - 1$) specializations: any conjugate-self-dual
profile of purity weight `2 * k - 1` (including `w = 1` for `k = 1`) with a parallel embedding
has even dimension `n`. -/
theorem even_dim_of_even_modular_weight_parallel {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} (k : ℤ) {h : HodgeTateProfile ι n}
    (hcsd : IsConjugateSelfDualHT I (2 * k - 1) h) {τ : ι} (hpar : h (I.conj τ) = h τ) :
    Even n :=
  hcsd.even_dim_of_odd_weight hpar ⟨k - 1, by ring⟩

/-!
## 5. Cyclotomic-CM Multiplier Sign, Matrix Symmetry, and BLGGT Twist Necessity
-/

/-- The CHT multiplier sign $\nu(r(c_v)) \in \{+1, -1\}$ of a character of the form
$\nu \circ r = \varepsilon_\ell^{-w} \delta_{E/F^+}^m$ evaluated at a complex conjugation $c_v$,
where $\varepsilon_\ell(c_v) = -1$, $\delta_{E/F^+}(c_v) = -1$, and $(-1)^{-w} = (-1)^w$ in
$\mathbb{Z}^\times$. -/
def cyclotomicCMSign (w m : ℤ) : ℤ :=
  (((-1 : ℤˣ) ^ w : ℤˣ) : ℤ) * (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ)

/-- Agreement of `cyclotomicCMSign w m` with the literal evaluation
$(-1)^{-w} \cdot (-1)^m$ of $\varepsilon_\ell(c_v)^{-w} \delta_{E/F^+}(c_v)^m$. -/
theorem cyclotomicCMSign_eq_raw_multiplier_eval (w m : ℤ) :
    (((-1 : ℤˣ) ^ (-w) : ℤˣ) : ℤ) * (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) = cyclotomicCMSign w m := by
  change ((-w).negOnePow : ℤ) * (m.negOnePow : ℤ) = (w.negOnePow : ℤ) * (m.negOnePow : ℤ)
  rw [Int.negOnePow_neg]

@[simp]
theorem cyclotomicCMSign_zero_zero : cyclotomicCMSign 0 0 = 1 := rfl

@[simp]
theorem cyclotomicCMSign_one_zero : cyclotomicCMSign 1 0 = -1 := rfl

@[simp]
theorem cyclotomicCMSign_zero_one : cyclotomicCMSign 0 1 = -1 := rfl

@[simp]
theorem cyclotomicCMSign_neg_left (w m : ℤ) : cyclotomicCMSign (-w) m = cyclotomicCMSign w m := by
  change ((-w).negOnePow : ℤ) * (m.negOnePow : ℤ) = (w.negOnePow : ℤ) * (m.negOnePow : ℤ)
  rw [Int.negOnePow_neg]

@[simp]
theorem cyclotomicCMSign_neg_right (w m : ℤ) : cyclotomicCMSign w (-m) = cyclotomicCMSign w m := by
  change (w.negOnePow : ℤ) * ((-m).negOnePow : ℤ) = (w.negOnePow : ℤ) * (m.negOnePow : ℤ)
  rw [Int.negOnePow_neg]

/-- Product-to-difference reduction for `cyclotomicCMSign`. -/
theorem cyclotomicCMSign_eq_sub_negOnePow (w m : ℤ) :
    cyclotomicCMSign w m = ((w - m).negOnePow : ℤ) := by
  change (w.negOnePow : ℤ) * (m.negOnePow : ℤ) = ((w - m).negOnePow : ℤ)
  rw [Int.negOnePow_sub, Units.val_mul]

/-- Every `cyclotomicCMSign w m` equals either `1` or `-1`. -/
theorem cyclotomicCMSign_eq_one_or_neg_one (w m : ℤ) :
    cyclotomicCMSign w m = 1 ∨ cyclotomicCMSign w m = -1 := by
  rw [cyclotomicCMSign_eq_sub_negOnePow]
  rcases Int.units_eq_one_or (w - m).negOnePow with h | h
  · rw [h]
    exact Or.inl rfl
  · rw [h]
    exact Or.inr rfl

/-- Every `cyclotomicCMSign w m` lies in `({1, -1} : Set ℤ)`. -/
theorem cyclotomicCMSign_mem_pair (w m : ℤ) : cyclotomicCMSign w m ∈ ({1, -1} : Set ℤ) := by
  rcases cyclotomicCMSign_eq_one_or_neg_one w m with h | h
  · simp [h]
  · simp [h]

/-- Squaring `cyclotomicCMSign w m` always yields `1`. -/
@[scoped simp]
theorem cyclotomicCMSign_mul_self (w m : ℤ) : cyclotomicCMSign w m * cyclotomicCMSign w m = 1 := by
  rcases cyclotomicCMSign_eq_one_or_neg_one w m with h | h
  · rw [h]
    ring
  · rw [h]
    ring

/-- Symplectic CHT sign criterion: `cyclotomicCMSign w m = 1 ↔ Even (w - m)`. -/
theorem cyclotomicCMSign_eq_one_iff_even_sub (w m : ℤ) :
    cyclotomicCMSign w m = 1 ↔ Even (w - m) := by
  constructor
  · intro h
    by_contra hnot
    rw [cyclotomicCMSign_eq_sub_negOnePow,
      Int.negOnePow_odd _ (Int.not_even_iff_odd.mp hnot)] at h
    exact absurd h (by decide)
  · intro hev
    rw [cyclotomicCMSign_eq_sub_negOnePow, Int.negOnePow_even _ hev]
    rfl

/-- Orthogonal CHT sign criterion: `cyclotomicCMSign w m = -1 ↔ Odd (w - m)`. -/
theorem cyclotomicCMSign_eq_neg_one_iff_odd_sub (w m : ℤ) :
    cyclotomicCMSign w m = -1 ↔ Odd (w - m) := by
  constructor
  · intro h
    by_contra hnot
    rw [cyclotomicCMSign_eq_sub_negOnePow,
      Int.negOnePow_even _ (Int.not_odd_iff_even.mp hnot)] at h
    exact absurd h (by decide)
  · intro hodd
    rw [cyclotomicCMSign_eq_sub_negOnePow, Int.negOnePow_odd _ hodd]
    rfl

/-- Untwisted cyclotomic multiplier ($m = 0$): `Even w ↔ cyclotomicCMSign w 0 = 1`. -/
theorem even_iff_cyclotomicCMSign_zero_eq_one (w : ℤ) : Even w ↔ cyclotomicCMSign w 0 = 1 := by
  simpa only [sub_zero] using (cyclotomicCMSign_eq_one_iff_even_sub w 0).symm

/-- Untwisted cyclotomic multiplier ($m = 0$): `Odd w ↔ cyclotomicCMSign w 0 = -1`. -/
theorem odd_iff_cyclotomicCMSign_zero_eq_neg_one (w : ℤ) : Odd w ↔ cyclotomicCMSign w 0 = -1 := by
  simpa only [sub_zero] using (cyclotomicCMSign_eq_neg_one_iff_odd_sub w 0).symm

/-- CHT canonical normalization ($w = n - 1$): `cyclotomicCMSign (n - 1) m = -1 ↔ Even (n - m)`. -/
theorem cht_canonical_sign_eq_neg_one_iff (n : ℕ) (m : ℤ) :
    cyclotomicCMSign ((n : ℤ) - 1) m = -1 ↔ Even ((n : ℤ) - m) := by
  rw [cyclotomicCMSign_eq_neg_one_iff_odd_sub]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩⟩

/-- Complementary CHT canonical sign criterion: `cyclotomicCMSign (n - 1) m = 1 ↔ Odd (n - m)`. -/
theorem cht_canonical_sign_eq_one_iff (n : ℕ) (m : ℤ) :
    cyclotomicCMSign ((n : ℤ) - 1) m = 1 ↔ Odd ((n : ℤ) - m) := by
  rw [cyclotomicCMSign_eq_one_iff_even_sub]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩

/-- Linear-algebraic determinant identity for skew-symmetric matrices in odd dimension: if
`Odd n` and `B.transpose = -B` over any commutative ring `R`, then `2 * B.det = 0`. -/
theorem two_mul_det_eq_zero_of_transpose_eq_neg {R : Type*} [CommRing R] {n : ℕ}
    (hodd : Odd n) (B : Matrix (Fin n) (Fin n) R) (hskew : B.transpose = -B) :
    2 * B.det = 0 := by
  have hdet1 : B.transpose.det = B.det := Matrix.det_transpose B
  rw [hskew, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow] at hdet1
  calc
    2 * B.det = B.det + B.det := two_mul B.det
    _ = -1 * B.det + B.det := by nth_rw 1 [← hdet1]
    _ = 0 := by ring

/-- Over a characteristic-zero integral domain `R`, no invertible odd-dimensional matrix `B` can
be skew-symmetric (`B.transpose = -B`). In $\mathcal{G}_n = (\mathrm{GL}_n \times \mathrm{GL}_1)
\rtimes \{1, \mathfrak{j}\}$ where $r(c_v)^2 = 1 \iff B^T = -\nu(r(c_v)) B$, this rules out the
symplectic CHT sign $\nu(r(c_v)) = +1$ whenever `Odd n`. -/
theorem not_isUnit_det_of_transpose_eq_neg_odd {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (hodd : Odd n) (B : Matrix (Fin n) (Fin n) R) (hskew : B.transpose = -B) :
    ¬ IsUnit B.det := by
  intro hu
  have h2 : (2 : R) * B.det = 0 := two_mul_det_eq_zero_of_transpose_eq_neg hodd B hskew
  exact hu.ne_zero ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- For any odd dimension `n` and invertible matrix `B` over a characteristic-zero domain `R`
satisfying the $\mathcal{G}_n$ involution relation `B.transpose = (-s) • B` with
`s ∈ ({1, -1} : Set ℤ)`, the CHT sign `s` must equal `-1`. -/
theorem sign_eq_neg_one_of_polarized_pairing_odd {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {n : ℕ} (hodd : Odd n) {s : ℤ} (hs : s ∈ ({1, -1} : Set ℤ))
    (B : Matrix (Fin n) (Fin n) R) (hunit : IsUnit B.det)
    (hpair : B.transpose = (-s) • B) :
    s = -1 := by
  rcases hs with rfl | hs_neg
  · exfalso
    have hskew : B.transpose = -B := by simpa only [neg_smul, one_smul] using hpair
    exact not_isUnit_det_of_transpose_eq_neg_odd hodd B hskew hunit
  · exact Set.mem_singleton_iff.mp hs_neg

/-- BLGGT Odd-Dimension Cyclotomic Twist Necessity Theorem (BLGGT 2014, §2.1):
if `Odd n` and `h : HodgeTateProfile ι n` is conjugate-self-dual of purity weight `w` with a
parallel embedding `h (I.conj τ) = h τ`, then `Even w`, the untwisted cyclotomic multiplier has
obstructed symplectic sign `cyclotomicCMSign w 0 = 1`, `cyclotomicCMSign w m = -1 ↔ Odd m`, and
any invertible pairing matrix `B.transpose = (-cyclotomicCMSign w m) • B` over a characteristic-0
integral domain forces `Odd m` (hence `m ≠ 0`). -/
theorem blggt_odd_dim_cyclotomic_twist_necessity {ι : Type*} {n : ℕ}
    {I : CMPlaceInvolution ι} {w : ℤ} {h : HodgeTateProfile ι n}
    (hodd : Odd n) (hcsd : IsConjugateSelfDualHT I w h)
    {τ : ι} (hpar : h (I.conj τ) = h τ) :
    Even w ∧
      cyclotomicCMSign w 0 = 1 ∧
      (∀ m : ℤ, cyclotomicCMSign w m = -1 ↔ Odd m) ∧
      (∀ {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (m : ℤ)
          (B : Matrix (Fin n) (Fin n) R),
          IsUnit B.det → B.transpose = (-cyclotomicCMSign w m) • B → Odd m) := by
  have hevw : Even w := hcsd.even_weight_of_odd_dim hpar hodd
  have hsign0 : cyclotomicCMSign w 0 = 1 :=
    (even_iff_cyclotomicCMSign_zero_eq_one w).mp hevw
  have htwist : ∀ m : ℤ, cyclotomicCMSign w m = -1 ↔ Odd m := by
    intro m
    rw [cyclotomicCMSign_eq_neg_one_iff_odd_sub]
    obtain ⟨k, rfl⟩ := hevw
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨k - r - 1, by omega⟩
    · rintro ⟨r, hr⟩
      exact ⟨k - r - 1, by omega⟩
  refine ⟨hevw, hsign0, htwist, ?_⟩
  intro R _ _ _ m B hunit hpair
  exact (htwist m).mp
    (sign_eq_neg_one_of_polarized_pairing_odd hodd (cyclotomicCMSign_mem_pair w m) B hunit hpair)

/-!
## 6. CHT Dominant Highest-Weight Bijection ($\mathbb{Z}_+^n \leftrightarrow$ Regular HT Tuples)
-/

/-- The CHT dominant algebraic weight cone $\mathbb{Z}_+^n$ (CHT 2008, §3.1): `n`-tuples of
integers `a : Fin n → ℤ` in weakly decreasing (`Antitone`) order
$a_0 \ge a_1 \ge \dots \ge a_{n-1}$. -/
def IsCHTDominantWeight {n : ℕ} (a : Fin n → ℤ) : Prop :=
  Antitone a

/-- Forward CHT dictionary sending an algebraic weight tuple `a : Fin n → ℤ` to the ordered
Hodge–Tate tuple `i ↦ a (Fin.rev i) + i`, i.e., rearranging $\{a_j + (n - 1 - j)\}_{j=0}^{n-1}$
into increasing index order. -/
def chtWeightToHT {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : ℤ :=
  a (Fin.rev i) + (i.1 : ℤ)

/-- Inverse CHT dictionary recovering the dominant algebraic weight tuple `j ↦ f (Fin.rev j) -
(Fin.rev j)` from a regular Hodge–Tate tuple `f : Fin n → ℤ`. -/
def htToCHTWeight {n : ℕ} (f : Fin n → ℤ) (j : Fin n) : ℤ :=
  f (Fin.rev j) - ((Fin.rev j).1 : ℤ)

@[simp]
theorem chtWeightToHT_apply {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    chtWeightToHT a i = a (Fin.rev i) + (i.1 : ℤ) := rfl

@[simp]
theorem htToCHTWeight_apply {n : ℕ} (f : Fin n → ℤ) (j : Fin n) :
    htToCHTWeight f j = f (Fin.rev j) - ((Fin.rev j).1 : ℤ) := rfl

/-- Left inverse law: `htToCHTWeight (chtWeightToHT a) = a`. -/
@[simp]
theorem htToCHTWeight_chtWeightToHT {n : ℕ} (a : Fin n → ℤ) :
    htToCHTWeight (chtWeightToHT a) = a := by
  funext j
  simp only [htToCHTWeight_apply, chtWeightToHT_apply, Fin.rev_rev, add_sub_cancel_right]

/-- Right inverse law: `chtWeightToHT (htToCHTWeight f) = f`. -/
@[simp]
theorem chtWeightToHT_htToCHTWeight {n : ℕ} (f : Fin n → ℤ) :
    chtWeightToHT (htToCHTWeight f) = f := by
  funext i
  simp only [chtWeightToHT_apply, htToCHTWeight_apply, Fin.rev_rev, sub_add_cancel]

/-- Every antitone CHT weight `a` maps under `chtWeightToHT` to a strictly increasing
Hodge–Tate tuple. -/
theorem strictMono_chtWeightToHT_of_antitone {n : ℕ} {a : Fin n → ℤ} (ha : Antitone a) :
    StrictMono (chtWeightToHT a) := by
  intro i j hij
  have hale : a (Fin.rev i) ≤ a (Fin.rev j) := ha (le_of_lt (Fin.rev_lt_rev.mpr hij))
  have hij_val : (i.1 : ℤ) < (j.1 : ℤ) := Nat.cast_lt.mpr hij
  simp only [chtWeightToHT_apply]
  omega

/-- Every strictly increasing integer Hodge–Tate tuple `f : Fin n → ℤ` maps under `htToCHTWeight`
to an antitone CHT dominant weight, by `strictMono_iff_monotone_sub_val`. -/
theorem antitone_htToCHTWeight_of_strictMono {n : ℕ} {f : Fin n → ℤ} (hf : StrictMono f) :
    Antitone (htToCHTWeight f) := by
  have hmono := (strictMono_iff_monotone_sub_val f).mp hf
  exact fun _ _ hj ↦ hmono (Fin.rev_le_rev.mpr hj)

/-- `chtWeightToHT a` is strictly increasing if and only if `a` is a CHT dominant weight. -/
@[scoped simp]
theorem strictMono_chtWeightToHT_iff {n : ℕ} (a : Fin n → ℤ) :
    StrictMono (chtWeightToHT a) ↔ IsCHTDominantWeight a := by
  change StrictMono (chtWeightToHT a) ↔ Antitone a
  constructor
  · intro hsm
    have hant := antitone_htToCHTWeight_of_strictMono hsm
    simpa only [htToCHTWeight_chtWeightToHT] using hant
  · exact strictMono_chtWeightToHT_of_antitone

/-- `htToCHTWeight f` is a CHT dominant weight if and only if `f` is strictly increasing. -/
@[scoped simp]
theorem isCHTDominantWeight_htToCHTWeight_iff {n : ℕ} (f : Fin n → ℤ) :
    IsCHTDominantWeight (htToCHTWeight f) ↔ StrictMono f := by
  change Antitone (htToCHTWeight f) ↔ StrictMono f
  constructor
  · intro hdom
    have hsm := strictMono_chtWeightToHT_of_antitone hdom
    simpa only [chtWeightToHT_htToCHTWeight] using hsm
  · exact antitone_htToCHTWeight_of_strictMono

/-- Exact bijection (`Equiv`) between CHT dominant highest weights `{a : Fin n → ℤ // Antitone a}`
($\mathbb{Z}_+^n$) and regular Hodge–Tate weight tuples `{f : Fin n → ℤ // StrictMono f}`. -/
def chtDominantWeightEquivRegularHT (n : ℕ) :
    {a : Fin n → ℤ // Antitone a} ≃ {f : Fin n → ℤ // StrictMono f} where
  toFun a := ⟨chtWeightToHT a.1, strictMono_chtWeightToHT_of_antitone a.2⟩
  invFun f := ⟨htToCHTWeight f.1, antitone_htToCHTWeight_of_strictMono f.2⟩
  left_inv a := Subtype.ext (htToCHTWeight_chtWeightToHT a.1)
  right_inv f := Subtype.ext (chtWeightToHT_htToCHTWeight f.1)

/-- Profile-level forward CHT dictionary sending `a : ι → Fin n → ℤ` to a `HodgeTateProfile`. -/
def chtProfileToHT {ι : Type*} {n : ℕ} (a : ι → Fin n → ℤ) : HodgeTateProfile ι n :=
  fun τ ↦ chtWeightToHT (a τ)

/-- Profile-level inverse CHT dictionary sending `h : HodgeTateProfile ι n` to `ι → Fin n → ℤ`. -/
def htProfileToCHT {ι : Type*} {n : ℕ} (h : HodgeTateProfile ι n) : ι → Fin n → ℤ :=
  fun τ ↦ htToCHTWeight (h τ)

@[simp]
theorem chtProfileToHT_apply {ι : Type*} {n : ℕ} (a : ι → Fin n → ℤ) (τ : ι) (i : Fin n) :
    chtProfileToHT a τ i = a τ (Fin.rev i) + (i.1 : ℤ) := rfl

@[simp]
theorem htProfileToCHT_chtProfileToHT {ι : Type*} {n : ℕ} (a : ι → Fin n → ℤ) :
    htProfileToCHT (chtProfileToHT a) = a := by
  ext τ j
  exact congrFun (htToCHTWeight_chtWeightToHT (a τ)) j

@[simp]
theorem chtProfileToHT_htProfileToCHT {ι : Type*} {n : ℕ} (h : HodgeTateProfile ι n) :
    chtProfileToHT (htProfileToCHT h) = h := by
  ext τ i
  exact congrFun (chtWeightToHT_htToCHTWeight (h τ)) i

/-- Profile-level bijection between labeled CHT dominant weights $(\mathbb{Z}_+^n)^\iota$ and
regular labeled Hodge–Tate profiles. -/
def chtDominantProfileEquivRegularHT (ι : Type*) (n : ℕ) :
    {a : ι → Fin n → ℤ // ∀ τ : ι, IsCHTDominantWeight (a τ)} ≃
      {h : HodgeTateProfile ι n // IsRegularHT h} where
  toFun a := ⟨chtProfileToHT a.1, fun τ ↦ strictMono_chtWeightToHT_of_antitone (a.2 τ)⟩
  invFun h := ⟨htProfileToCHT h.1, fun τ ↦ antitone_htToCHTWeight_of_strictMono (h.2 τ)⟩
  left_inv a := Subtype.ext (htProfileToCHT_chtProfileToHT a.1)
  right_inv h := Subtype.ext (chtProfileToHT_htProfileToCHT h.1)

/-- Trivial CHT weight `a = 0` maps to the standard consecutive Hodge–Tate tuple
`{0, 1, ..., n - 1}`. -/
theorem chtWeightToHT_zero (n : ℕ) (i : Fin n) : chtWeightToHT (0 : Fin n → ℤ) i = (i.1 : ℤ) := by
  simp [chtWeightToHT]

/-- Fundamental index reflection identity on `Fin n`: `(i.1 : ℤ) + ((Fin.rev i).1 : ℤ) = n - 1`. -/
theorem val_add_val_rev_eq_pred_dim {n : ℕ} (i : Fin n) :
    (i.1 : ℤ) + ((Fin.rev i).1 : ℤ) = (n : ℤ) - 1 := by
  have hi : i.1 < n := i.isLt
  rw [Fin.val_rev]
  omega

/-- Translation of `IsConjugateSelfDualHT I w` across the CHT highest-weight dictionary:
`chtProfileToHT a` is conjugate-self-dual of purity weight `w` if and only if
`a (I.conj τ) i + a τ (Fin.rev i) = w - ((n : ℤ) - 1)` for all `τ` and `i`. -/
theorem chtProfileToHT_isConjugateSelfDualHT_iff {ι : Type*} {n : ℕ}
    (I : CMPlaceInvolution ι) (w : ℤ) (a : ι → Fin n → ℤ) :
    IsConjugateSelfDualHT I w (chtProfileToHT a) ↔
      ∀ (τ : ι) (i : Fin n), a (I.conj τ) i + a τ (Fin.rev i) = w - ((n : ℤ) - 1) := by
  constructor
  · intro hcsd τ i
    have hrev := hcsd τ (Fin.rev i)
    simp only [chtProfileToHT_apply, Fin.rev_rev] at hrev
    have hcomm := val_add_val_rev_eq_pred_dim i
    omega
  · intro ha τ i
    have hrev := ha τ (Fin.rev i)
    simp only [chtProfileToHT_apply, Fin.rev_rev] at hrev ⊢
    have hidx := val_add_val_rev_eq_pred_dim i
    omega

/-- In CHT's canonical purity-weight normalization `w = (n : ℤ) - 1`, conjugate-self-duality is
equivalent to the exact contragredient highest-weight law `a (I.conj τ) i = -a τ (Fin.rev i)`. -/
theorem chtProfileToHT_isConjugateSelfDualHT_pred_dim_iff {ι : Type*} {n : ℕ}
    (I : CMPlaceInvolution ι) (a : ι → Fin n → ℤ) :
    IsConjugateSelfDualHT I ((n : ℤ) - 1) (chtProfileToHT a) ↔
      ∀ (τ : ι) (i : Fin n), a (I.conj τ) i = -a τ (Fin.rev i) := by
  rw [chtProfileToHT_isConjugateSelfDualHT_iff]
  refine forall_congr' (fun τ ↦ forall_congr' (fun i ↦ ?_))
  omega

/-!
## 7. Classical Arithmetic Producers and Sharpness Counterexamples
-/

/-- The standard trivial-cohomological-weight CHT profile `h τ i = i` (`{0, 1, ..., n - 1}` at
every embedding `τ`), corresponding to the trivial CHT highest weight `a = 0`. -/
def standardCHTProfile (ι : Type*) (n : ℕ) : HodgeTateProfile ι n :=
  fun _ i ↦ (i.1 : ℤ)

@[simp]
theorem standardCHTProfile_apply (ι : Type*) (n : ℕ) (τ : ι) (i : Fin n) :
    standardCHTProfile ι n τ i = (i.1 : ℤ) := rfl

/-- `standardCHTProfile ι n` coincides with `chtProfileToHT 0`, is regular, is parallel, and is
conjugate-self-dual of canonical purity weight `(n : ℤ) - 1`. -/
theorem standardCHTProfile_properties {ι : Type*} (I : CMPlaceInvolution ι) (n : ℕ) :
    standardCHTProfile ι n = chtProfileToHT (0 : ι → Fin n → ℤ) ∧
      IsRegularHT (standardCHTProfile ι n) ∧
      IsParallelProfile I (standardCHTProfile ι n) ∧
      IsConjugateSelfDualHT I ((n : ℤ) - 1) (standardCHTProfile ι n) := by
  refine ⟨?_, ?_, fun _ ↦ rfl, fun _ i ↦ val_add_val_rev_eq_pred_dim i⟩
  · ext τ i
    simp [standardCHTProfile, chtProfileToHT]
  · intro τ i j hij
    exact Nat.cast_lt.mpr hij

/-- Concrete `0`-hypothesis 3-dimensional standard CHT profile `{0, 1, 2}` over `Bool`. -/
def standardCHTThreeBool : HodgeTateProfile Bool 3 :=
  standardCHTProfile Bool 3

/-- Concrete `0`-hypothesis regularity, parallelism, conjugate-self-duality (`w = 2`), and
Tate-twist witnesses for `standardCHTThreeBool`. -/
theorem standardCHTThreeBool_witnesses :
    IsRegularHT standardCHTThreeBool ∧
      IsParallelProfile boolCMInvolution standardCHTThreeBool ∧
      IsConjugateSelfDualHT boolCMInvolution 2 standardCHTThreeBool ∧
      IsRegularHT (tateTwistHT 1 standardCHTThreeBool) ∧
      htProfileToCHT standardCHTThreeBool = 0 ∧
      (chtDominantWeightEquivRegularHT 3 ⟨0, fun _ _ _ ↦ le_rfl⟩).1 =
        standardCHTThreeBool true ∧
      (chtDominantProfileEquivRegularHT Bool 3 ⟨0, fun _ _ _ _ ↦ le_rfl⟩).1 =
        standardCHTThreeBool := by
  have hp := standardCHTProfile_properties boolCMInvolution 3
  refine ⟨hp.2.1, hp.2.2.1, hp.2.2.2, (isRegularHT_tateTwistHT_iff 1 _).mpr hp.2.1, ?_,
    by decide, ?_⟩
  · change htProfileToCHT (standardCHTProfile Bool 3) = 0
    rw [hp.1, htProfileToCHT_chtProfileToHT]
  · exact hp.1.symm

/-- Parallel 2-dimensional Hodge–Tate profile `{0, k - 1}` of a classical holomorphic modular
eigenform of weight `k ≥ 2` (or an elliptic curve when `k = 2`), of purity weight `w = k - 1`. -/
def modularFormHTProfile (k : ℤ) (ι : Type*) : HodgeTateProfile ι 2 :=
  fun _ i ↦ if i.1 = 0 then 0 else k - 1

@[simp]
theorem modularFormHTProfile_zero (k : ℤ) (ι : Type*) (τ : ι) :
    modularFormHTProfile k ι τ 0 = 0 := rfl

@[simp]
theorem modularFormHTProfile_one (k : ℤ) (ι : Type*) (τ : ι) :
    modularFormHTProfile k ι τ 1 = k - 1 := rfl

/-- For every weight `k ≥ 2`, `modularFormHTProfile k ι` is regular, parallel, and
conjugate-self-dual of purity weight `w = k - 1`. -/
theorem modularFormHTProfile_properties {k : ℤ} (hk : 2 ≤ k) {ι : Type*}
    (I : CMPlaceInvolution ι) :
    IsRegularHT (modularFormHTProfile k ι) ∧
      IsParallelProfile I (modularFormHTProfile k ι) ∧
      IsConjugateSelfDualHT I (k - 1) (modularFormHTProfile k ι) := by
  refine ⟨?_, fun _ ↦ rfl, ?_⟩
  · intro τ i j hij
    fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl 0)
      · change (0 : ℤ) < k - 1
        omega
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl 1)
  · intro τ i
    fin_cases i
    · change (0 : ℤ) + (k - 1) = k - 1
      omega
    · change (k - 1) + 0 = k - 1
      omega

/-- Concrete `0`-hypothesis elliptic-curve Hodge–Tate profile `{0, 1}` over `Bool` (`w = 1`). -/
def ellipticCurveHTProfile : HodgeTateProfile Bool 2 := modularFormHTProfile 2 Bool

/-- Concrete `0`-hypothesis regularity, parallelism, conjugate-self-duality, dual-twist,
`htMultiset`, and CHT-bijection witnesses for `ellipticCurveHTProfile`. -/
theorem ellipticCurveHTProfile_witnesses :
    IsRegularHT ellipticCurveHTProfile ∧
      IsParallelProfile boolCMInvolution ellipticCurveHTProfile ∧
      IsConjugateSelfDualHT boolCMInvolution 1 ellipticCurveHTProfile ∧
      dualTwistHT 1 ellipticCurveHTProfile = ellipticCurveHTProfile ∧
      (htMultiset (ellipticCurveHTProfile true)).Nodup ∧
      (chtDominantWeightEquivRegularHT 2 ⟨0, fun _ _ _ ↦ le_rfl⟩).1 =
        ellipticCurveHTProfile true := by
  have hp := modularFormHTProfile_properties (by decide : (2 : ℤ) ≤ 2) boolCMInvolution
  refine ⟨hp.1, hp.2.1, hp.2.2, ?_, hp.1.nodup_htMultiset true, by decide⟩
  ext τ i
  fin_cases i
  · rfl
  · rfl

/-- Concrete CHT dominant highest weight `![0, 0]` of an elliptic curve (`k = 2`). -/
def ellipticCurveCHTWeight : Fin 2 → ℤ := ![0, 0]

/-- Concrete `0`-hypothesis producer witnessing `IsCHTDominantWeight ellipticCurveCHTWeight`. -/
theorem isCHTDominantWeight_ellipticCurveCHTWeight :
    IsCHTDominantWeight ellipticCurveCHTWeight := by
  have hht : chtWeightToHT ellipticCurveCHTWeight = ellipticCurveHTProfile true := by decide
  rw [← strictMono_chtWeightToHT_iff, hht]
  exact ellipticCurveHTProfile_witnesses.1 true

/-- Concrete `0`-hypothesis Hodge–Tate profile `{0, 11}` of Ramanujan's $\Delta$ (`w = 11`). -/
def ramanujanDeltaHTProfile : HodgeTateProfile Bool 2 := modularFormHTProfile 12 Bool

/-- Concrete CHT dominant highest weight `![10, 0]` of Ramanujan's $\Delta$ (`k = 12`). -/
def ramanujanDeltaCHTWeight : Fin 2 → ℤ := ![10, 0]

/-- Concrete `0`-hypothesis witnesses for `ramanujanDeltaHTProfile` and `IsCHTDominantWeight`. -/
theorem ramanujanDelta_and_dominant_witnesses :
    IsRegularHT ramanujanDeltaHTProfile ∧
      IsParallelProfile boolCMInvolution ramanujanDeltaHTProfile ∧
      IsConjugateSelfDualHT boolCMInvolution 11 ramanujanDeltaHTProfile ∧
      (htMultiset (ramanujanDeltaHTProfile true)).Nodup ∧
      IsCHTDominantWeight (0 : Fin 3 → ℤ) ∧
      IsCHTDominantWeight ramanujanDeltaCHTWeight ∧
      htToCHTWeight (ramanujanDeltaHTProfile true) = ramanujanDeltaCHTWeight := by
  have hp := modularFormHTProfile_properties (by decide : (2 : ℤ) ≤ 12) boolCMInvolution
  have hht : chtWeightToHT ramanujanDeltaCHTWeight = ramanujanDeltaHTProfile true := by decide
  have hdom : IsCHTDominantWeight ramanujanDeltaCHTWeight := by
    rw [← strictMono_chtWeightToHT_iff, hht]
    exact hp.1 true
  have hinv : htToCHTWeight (ramanujanDeltaHTProfile true) = ramanujanDeltaCHTWeight := by
    rw [← hht, htToCHTWeight_chtWeightToHT]
  exact ⟨hp.1, hp.2.1, hp.2.2, hp.1.nodup_htMultiset true, fun _ _ _ ↦ le_rfl, hdom, hinv⟩

/-- Non-parallel 1-dimensional CM algebraic Hecke character Hodge–Tate profile on `Bool`. -/
def cmHeckeCharHTProfile : HodgeTateProfile Bool 1 := fun τ _ ↦ if τ then 1 else 0

/-- `cmHeckeCharHTProfile` is regular and conjugate-self-dual of weight `1`, yet non-parallel. -/
theorem cmHeckeCharHTProfile_properties :
    IsRegularHT cmHeckeCharHTProfile ∧
      IsConjugateSelfDualHT boolCMInvolution 1 cmHeckeCharHTProfile ∧
      ¬ IsParallelProfile boolCMInvolution cmHeckeCharHTProfile ∧
      ((chtDominantProfileEquivRegularHT Bool 1).symm
        ⟨cmHeckeCharHTProfile, fun _ i j hij ↦
          absurd (Subsingleton.elim i j) (ne_of_lt hij)⟩).1 = cmHeckeCharHTProfile := by
  refine ⟨fun _ i j hij ↦ absurd (Subsingleton.elim i j) (ne_of_lt hij), ?_, ?_, ?_⟩
  · intro τ i
    fin_cases i
    cases τ
    · rfl
    · rfl
  · exact fun hpar ↦ zero_ne_one (congrFun (hpar true) 0)
  · ext τ i
    fin_cases i
    cases τ
    · rfl
    · rfl

/-- Sharpness of parallelism (`h (I.conj τ) = h τ`) in `even_weight_of_odd_dim`:
`cmHeckeCharHTProfile` has `Odd 1`, `IsRegularHT`, and `IsConjugateSelfDualHT` of odd weight `1`. -/
theorem exists_nonparallel_cm_odd_dim_odd_purity :
    ∃ (I : CMPlaceInvolution Bool) (h : HodgeTateProfile Bool 1),
      I.IsCMFixedPointFree ∧ IsRegularHT h ∧ IsConjugateSelfDualHT I 1 h ∧
        Odd (1 : ℕ) ∧ Odd (1 : ℤ) ∧ ¬ IsParallelProfile I h :=
  ⟨boolCMInvolution, cmHeckeCharHTProfile, boolCMInvolution_isCMFixedPointFree,
    cmHeckeCharHTProfile_properties.1, cmHeckeCharHTProfile_properties.2.1,
    odd_one, odd_one, cmHeckeCharHTProfile_properties.2.2.1⟩

/-- Non-regular weakly increasing tuple `{0, 0, 2}` on `Fin 3`. -/
def nonRegularDegenerateLeft : Fin 3 → ℤ := ![0, 0, 2]

/-- Weight-`2` dual-twist partner `{0, 2, 2}` on `Fin 3` of `nonRegularDegenerateLeft`. -/
def nonRegularDegenerateRight : Fin 3 → ℤ := ![0, 2, 2]

/-- Sharpness of `StrictMono` (`IsRegularHT`) for set-support rigidity: `![0, 0, 2]` and
`![0, 2, 2]` are `Monotone`, dual twists at `w = 2`, and share support `{0, 2}`, yet differ. -/
theorem exists_monotone_same_support_ne_dualTwist :
    Monotone nonRegularDegenerateLeft ∧ Monotone nonRegularDegenerateRight ∧
      nonRegularDegenerateRight = dualTwistHT 2 (fun _ : Unit ↦ nonRegularDegenerateLeft) () ∧
      Finset.univ.image nonRegularDegenerateLeft = Finset.univ.image nonRegularDegenerateRight ∧
      nonRegularDegenerateLeft ≠ nonRegularDegenerateRight ∧
      nonRegularDegenerateLeft 1 + nonRegularDegenerateLeft (Fin.rev 1) ≠ 2 :=
  ⟨by decide, by decide, by decide, by decide,
    fun heq ↦ absurd (congrFun heq 1) (by decide), by decide⟩

/-- Without weak monotonicity (`Monotone`), even full multiset equality with multiplicities does
not determine a tuple `Fin 3 → ℤ` pointwise (`![0, 2, 1]` vs `![0, 1, 2]`). -/
theorem exists_unordered_same_multiset_ne :
    ∃ f g : Fin 3 → ℤ,
      StrictMono g ∧
        Finset.univ.val.map f = Finset.univ.val.map g ∧
        f ≠ g := by
  refine ⟨![0, 2, 1], ![0, 1, 2], by decide, by decide, ?_⟩
  intro heq
  exact absurd (congrFun heq 1) (by decide)

end GaloisRepresentations.BellaicheSignDichotomy.HodgeTateParity
