module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Radical

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.LatticeIntervals
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Cauchy $q$-Binomial Product Identity, Subspace Lattice Möbius Function, and Hall Radical Vanishing

This module develops the Cauchy–Rothe $q$-binomial product identity, Philip Hall's closed formula
for the Möbius function and Euler characteristic of the subspace lattice of a finite-dimensional
vector space over a finite division ring, and Hall's atom-join, coatom-meet, and `Order.radical`
Möbius vanishing theorems on locally finite complete lattices:

- **Cauchy–Rothe $q$-binomial product and alternating sum**: over any commutative ring $R$, the
  generating product $\prod_{j=0}^{n-1} (1 - q^j x) = \prod_{j=0}^{n-1} (1 - x q^j)$ expands as
  $\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^k$
  (`Finset.prod_one_sub_pow_mul_eq_sum_qBinom`, `Finset.prod_one_sub_mul_pow_eq_sum_qBinom`);
  specializing the universal identity over $\mathbb{Z}[X]$ at $x = 1$ and pushing forward along
  $\mathbb{Z}[X] \to R$ yields $\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = [n = 0]$ over
  any associative unital ring $R$ (`Finset.sum_alternating_pow_choose_two_qBinom`).
- **Hall's Möbius function on finite-dimensional subspace lattices**: every finitely generated
  module over a finite semiring has a locally finite submodule lattice
  (`Submodule.instLocallyFiniteOrderOfFinite`, scoped to `Submodule`), and for any finite division
  ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, finite-dimensional left $F$-vector space
  $V$, and associative unital ring $\mathbb{k}$, the Möbius function on `Submodule F V` is
  $\mu_{\mathbb{k}}(U, W) = (-1)^d q^{\binom{d}{2}}$ for $U \le W$ of codimension
  $d = \dim_F W - \dim_F U$ and $0$ otherwise (`IncidenceAlgebra.mu_submodule_apply`,
  `IncidenceAlgebra.mu_submodule_of_le`), with Euler characteristic
  $\chi_{\mathbb{k}}(\mathrm{Submodule}\, F\, V) = (-1)^{\dim_F V} q^{\binom{\dim_F V}{2}}$
  (`IncidenceAlgebra.eulerChar_submodule`).
- **Hall's atom-join, coatom-meet, and `Order.radical` Möbius vanishing**: in any locally finite
  complete lattice $\alpha$ and associative unital ring $\mathbb{k}$, localizing Weisner's theorem
  to closed intervals shows $\mu_{\mathbb{k}}(\bot, x) = 0$ whenever $x$ is not the supremum of the
  atoms below it (`IncidenceAlgebra.mu_bot_eq_zero_of_sSup_atoms_ne`, and in particular whenever
  $x \not\le \bigsqcup \{a \mid \mathrm{IsAtom}\, a\}$,
  `IncidenceAlgebra.mu_bot_eq_zero_of_not_le_sSup_atoms`); order duality yields
  $\mu_{\mathbb{k}}(x, \top) = 0$ whenever $x$ is not the infimum of the coatoms above it
  (`IncidenceAlgebra.mu_top_eq_zero_of_sInf_coatoms_ne`), and in particular whenever
  $\mathrm{Order.radical}\, \alpha \not\le x$ (`IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le`).
- **Concrete non-vacuity and sharpness witnesses**: exact evaluation
  $\chi_{\mathbb{Z}}(\mathrm{Submodule}\, \mathbb{F}_2\, \mathbb{F}_2^3) = -8$
  (`IncidenceAlgebra.eulerChar_submodule_zmod_two_fin_three`) and radical-vanishing sharpness on
  `Fin 3`, where $\mathrm{Order.radical}\,(\mathrm{Fin}\, 3) = 1 \not\le 0$ forces
  $\mu_{\mathbb{Z}}(0, 2) = 0$ while $\mu_{\mathbb{Z}}(1, 2) = -1 \ne 0$
  (`Order.radical_fin_three`, `IncidenceAlgebra.mu_fin_three_zero_two`,
  `IncidenceAlgebra.mu_fin_three_one_two`).

## Main declarations

- `Finset.prod_one_sub_pow_mul_eq_sum_qBinom`, `Finset.prod_one_sub_mul_pow_eq_sum_qBinom`,
  `Finset.sum_alternating_pow_choose_two_qBinom`: Cauchy–Rothe $q$-binomial product identities over
  commutative rings and alternating Gaussian binomial vanishing over arbitrary rings.
- `Submodule.instLocallyFiniteOrderOfFinite`, `IncidenceAlgebra.mu_submodule_apply`,
  `IncidenceAlgebra.mu_submodule_of_le`, `IncidenceAlgebra.eulerChar_submodule`: scoped locally
  finite order instance and Hall's Möbius and Euler characteristic formulas on finite-dimensional
  subspace lattices over finite division rings.
- `IncidenceAlgebra.mu_bot_eq_zero_of_sSup_atoms_ne`,
  `IncidenceAlgebra.mu_bot_eq_zero_of_not_le_sSup_atoms`,
  `IncidenceAlgebra.mu_top_eq_zero_of_sInf_coatoms_ne`,
  `IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le`: Hall's atom-join, coatom-meet, and
  `Order.radical` Möbius vanishing theorems on locally finite complete lattices.
- `IncidenceAlgebra.eulerChar_submodule_zmod_two_fin_three`, `Order.radical_fin_three`,
  `IncidenceAlgebra.mu_fin_three_zero_two`, `IncidenceAlgebra.mu_fin_three_one_two`: concrete
  subspace Euler characteristic and radical-vanishing sharpness witnesses.
-/

public section

/-! ### 1. Cauchy–Rothe $q$-binomial product identity and alternating vanishing -/

namespace Finset

section CauchyQBinomialCommRing

variable {R : Type*} [CommRing R]

/-- **Cauchy–Rothe $q$-binomial product identity**: over any commutative ring $R$, for all
$q, x \in R$ and $n \in \mathbb{N}$,
$\prod_{j=0}^{n-1} (1 - q^j x) = \sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^k$. -/
theorem prod_one_sub_pow_mul_eq_sum_qBinom (q x : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - q ^ j * x) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k * x ^ k := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', pow_zero, one_mul]
    have hshift :
        ∏ j ∈ Finset.range n, (1 - q ^ (j + 1) * x) =
          ∏ j ∈ Finset.range n, (1 - q ^ j * (q * x)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ, mul_assoc]
    rw [hshift, ih (q * x)]
    let A : ℕ → R := fun k ↦ (-1 : R) ^ k * q ^ (k.choose 2 + k) * qBinom q n k
    have hA :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k * (q * x) ^ k =
          ∑ k ∈ Finset.range (n + 1), A k * x ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [A]
        rw [mul_pow, pow_add]
        ring
    have hAn : A (n + 1) * x ^ (n + 1) = 0 := by
      simp [A, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), A k * x ^ k =
          1 + ∑ k ∈ Finset.range (n + 1), A (k + 1) * x ^ (k + 1) := by
      have h1 :
          ∑ k ∈ Finset.range (n + 2), A k * x ^ k =
            ∑ k ∈ Finset.range (n + 1), A k * x ^ k := by
        rw [Finset.sum_range_succ, hAn, add_zero]
      rw [← h1, Finset.sum_range_succ', add_comm]
      simp [A]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    rw [hA, mul_sub, mul_one, Finset.sum_mul, hsplit, add_sub_assoc, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    simp only [pow_zero, hc0, qBinom_zero_right, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    dsimp only [A]
    rw [qBinom_succ_succ, pow_add q ((k + 1).choose 2) (k + 1), hch, pow_succ (-1 : R),
      pow_succ x k]
    ring

/-- Right-power variant of the Cauchy–Rothe $q$-binomial product identity over any commutative ring
$R$: $\prod_{j=0}^{n-1} (1 - x q^j) = \sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q x^k$. -/
theorem prod_one_sub_mul_pow_eq_sum_qBinom (q x : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - x * q ^ j) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k * x ^ k := by
  simp_rw [mul_comm x (q ^ _)]
  exact prod_one_sub_pow_mul_eq_sum_qBinom q x n

end CauchyQBinomialCommRing

section CauchyQBinomialRing

/-- Alternating Gaussian $q$-binomial vanishing identity over any associative unital ring $R$: for
all $q \in R$ and $n \in \mathbb{N}$,
$\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q$ equals $1$ if $n = 0$ and $0$ otherwise. -/
theorem sum_alternating_pow_choose_two_qBinom {R : Type*} [Ring R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k =
      if n = 0 then 1 else 0 := by
  let φ : Polynomial ℤ →+* R :=
    Polynomial.eval₂RingHom' (Int.castRingHom R) q fun c ↦ Int.cast_commute c q
  have huniv := congr_arg φ (prod_one_sub_pow_mul_eq_sum_qBinom (Polynomial.X : Polynomial ℤ) 1 n)
  have hrhs :
      φ (∑ k ∈ Finset.range (n + 1),
          (-1 : Polynomial ℤ) ^ k * (Polynomial.X : Polynomial ℤ) ^ k.choose 2 *
            qBinom (Polynomial.X : Polynomial ℤ) n k * 1 ^ k) =
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ k.choose 2 * qBinom q n k := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, RingHom.map_qBinom]
    have hX : φ Polynomial.X = q := Polynomial.eval₂_X (Int.castRingHom R) q
    rw [hX]
  rw [hrhs] at huniv
  rw [← huniv]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)), map_zero,
      ite_eq_right hn]
    simp

end CauchyQBinomialRing

end Finset

/-! ### 2. Hall's Möbius function on finite-dimensional subspace lattices -/

namespace Submodule

noncomputable section

/-- For any finitely generated module $M$ over a finite semiring $R$ (in particular, any
finite-dimensional vector space over a finite division ring), the submodule lattice
`Submodule R M` is a locally finite order. Scoped to `Submodule` to avoid introducing an orphan
global instance. -/
scoped instance instLocallyFiniteOrderOfFinite {R M : Type*} [Semiring R]
    [Finite R] [AddCommMonoid M] [Module R M] [Module.Finite R M] :
    LocallyFiniteOrder (Submodule R M) := by
  have : Finite M := Module.finite_of_finite R
  have : Fintype (Submodule R M) := Fintype.ofFinite _
  exact @Fintype.toLocallyFiniteOrder _ _ _ (Classical.decRel _) (Classical.decRel _)

end

end Submodule

namespace IncidenceAlgebra

section SubmoduleMobius

variable (𝕜 : Type*) {F V : Type*} [Ring 𝕜] [DivisionRing F] [Finite F] [AddCommGroup V]
  [Module F V] [FiniteDimensional F V] [LocallyFiniteOrder (Submodule F V)]
  [DecidableEq (Submodule F V)]

/-- **Hall's subspace-lattice Möbius formula**: over a finite division ring $F$ of cardinality
$q = \mathrm{Nat.card}\, F$, a finite-dimensional left $F$-vector space $V$, and any associative
unital ring $\mathbb{k}$, the Möbius function on `Submodule F V` evaluates at $U, W \le V$ to
$(-1)^{\dim_F W - \dim_F U} q^{\binom{\dim_F W - \dim_F U}{2}}$ when $U \le W$, and $0$
otherwise. -/
theorem mu_submodule_apply (U W : Submodule F V) [Decidable (U ≤ W)] :
    mu 𝕜 U W =
      if U ≤ W then
        (-1 : 𝕜) ^ (Module.finrank F W - Module.finrank F U) *
          (Nat.card F : 𝕜) ^ (Module.finrank F W - Module.finrank F U).choose 2
      else 0 := by
  let : DecidableLE (Submodule F V) := Classical.decRel _
  let ν : IncidenceAlgebra 𝕜 (Submodule F V) :=
    { toFun := fun A B ↦
        if A ≤ B then
          (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
            (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2
        else 0
      eq_zero_of_not_le' := fun _ _ h ↦ ite_eq_right h }
  suffices hν : (mu 𝕜 : IncidenceAlgebra 𝕜 (Submodule F V)) = ν by
    exact (congr_fun (DFunLike.congr_fun hν U) W).trans (by dsimp [ν]; congr)
  symm
  refine left_inv_eq_right_inv ?_ zeta_mul_mu
  ext A C hAC
  rw [mul_apply, one_apply]
  have hzeta :
      ∑ B ∈ Finset.Icc A C, ν A B * zeta 𝕜 B C =
        ∑ B ∈ Finset.Icc A C,
          (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
            (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2 := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨hAB, hBC⟩ := Finset.mem_Icc.mp hB
    simp [ν, hAB, hBC]
  rw [hzeta]
  set d := Module.finrank F C - Module.finrank F A
  have hmaps :
      ∀ B ∈ Finset.Icc A C, Module.finrank F B - Module.finrank F A ∈ Finset.range (d + 1) := by
    intro B hB
    obtain ⟨hAB, hBC⟩ := Finset.mem_Icc.mp hB
    have hle1 : Module.finrank F A ≤ Module.finrank F B := Submodule.finrank_mono hAB
    have hle2 : Module.finrank F B ≤ Module.finrank F C := Submodule.finrank_mono hBC
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  have hfib :
      ∑ k ∈ Finset.range (d + 1),
          ∑ B ∈ (Finset.Icc A C).filter
              (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k),
            (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
              (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2 =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : 𝕜) ^ k * (Nat.card F : 𝕜) ^ k.choose 2 * qBinom (Nat.card F : 𝕜) d k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst :
        ∑ B ∈ (Finset.Icc A C).filter
            (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k),
            (-1 : 𝕜) ^ (Module.finrank F B - Module.finrank F A) *
              (Nat.card F : 𝕜) ^ (Module.finrank F B - Module.finrank F A).choose 2 =
          ∑ _B ∈ (Finset.Icc A C).filter
              (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k),
            ((-1 : 𝕜) ^ k * (Nat.card F : 𝕜) ^ k.choose 2) := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [(Finset.mem_filter.mp hB).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, (Nat.cast_commute _ _).eq]
    congr 1
    let : DecidablePred
        (fun B : Submodule F V ↦ A ≤ B ∧ B ≤ C ∧ Module.finrank F B = Module.finrank F A + k) :=
      Classical.decPred _
    have hset :
        (Finset.Icc A C).filter
            (fun B : Submodule F V ↦ Module.finrank F B - Module.finrank F A = k) =
          Finset.univ.filter
            (fun B : Submodule F V ↦
              A ≤ B ∧ B ≤ C ∧ Module.finrank F B = Module.finrank F A + k) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hAB, hBC⟩, hk⟩ ↦ ⟨hAB, hBC, ?_⟩, fun ⟨hAB, hBC, hk⟩ ↦ ⟨⟨hAB, hBC⟩, by omega⟩⟩
      have hle : Module.finrank F A ≤ Module.finrank F B := Submodule.finrank_mono hAB
      omega
    rw [hset, Submodule.card_le_and_le_and_finrank_eq hAC k, ← Nat.card_eq_fintype_card]
    exact RingHom.map_qBinom (Nat.castRingHom 𝕜) (Nat.card F) d k
  rw [hfib, Finset.sum_alternating_pow_choose_two_qBinom]
  have hd0 : d = 0 ↔ A = C := by
    refine ⟨fun hd ↦ Submodule.eq_of_le_of_finrank_eq hAC ?_, fun h ↦ by subst h; simp [d]⟩
    have hle : Module.finrank F A ≤ Module.finrank F C := Submodule.finrank_mono hAC
    omega
  simp [hd0]

/-- Evaluation of `IncidenceAlgebra.mu` on nested subspaces $U \le W$ of a finite-dimensional
vector space over a finite division ring. -/
theorem mu_submodule_of_le {U W : Submodule F V} (hUW : U ≤ W) :
    mu 𝕜 U W =
      (-1 : 𝕜) ^ (Module.finrank F W - Module.finrank F U) *
        (Nat.card F : 𝕜) ^ (Module.finrank F W - Module.finrank F U).choose 2 := by
  let : Decidable (U ≤ W) := Classical.propDecidable _
  rw [mu_submodule_apply, ite_eq_left hUW]

/-- The Euler characteristic $\chi_{\mathbb{k}}(\mathrm{Submodule}\, F\, V) = \mu_{\mathbb{k}}(\bot,
\top)$ of the subspace lattice of a finite-dimensional left vector space $V$ over a finite division
ring $F$ is $(-1)^{\dim_F V} (\mathrm{Nat.card}\, F)^{\binom{\dim_F V}{2}}$. -/
theorem eulerChar_submodule :
    eulerChar 𝕜 (Submodule F V) =
      (-1 : 𝕜) ^ Module.finrank F V * (Nat.card F : 𝕜) ^ (Module.finrank F V).choose 2 := by
  calc eulerChar 𝕜 (Submodule F V)
      = mu 𝕜 (⊥ : Submodule F V) ⊤ := rfl
    _ = (-1 : 𝕜) ^ (Module.finrank F (⊤ : Submodule F V) -
          Module.finrank F (⊥ : Submodule F V)) *
          (Nat.card F : 𝕜) ^
            (Module.finrank F (⊤ : Submodule F V) -
              Module.finrank F (⊥ : Submodule F V)).choose 2 :=
        mu_submodule_of_le 𝕜 bot_le
    _ = (-1 : 𝕜) ^ Module.finrank F V * (Nat.card F : 𝕜) ^ (Module.finrank F V).choose 2 := by
        rw [finrank_top, finrank_bot, Nat.sub_zero]

end SubmoduleMobius

/-! ### 3. Hall's atom-join, coatom-meet, and `Order.radical` Möbius vanishing -/

section HallRadicalVanishing

variable {𝕜 α : Type*} [Ring 𝕜] [CompleteLattice α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Hall's atom-join Möbius vanishing theorem**: in any locally finite complete lattice $\alpha$
and associative unital ring $\mathbb{k}$, if $x \in \alpha$ is not equal to the supremum of the
atoms below $x$, then $\mu_{\mathbb{k}}(\bot, x) = 0$. -/
theorem mu_bot_eq_zero_of_sSup_atoms_ne {x : α}
    (hx : sSup {a : α | IsAtom a ∧ a ≤ x} ≠ x) :
    mu 𝕜 ⊥ x = 0 := by
  induction hn : (Finset.Icc (⊥ : α) x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    set s : α := sSup {a : α | IsAtom a ∧ a ≤ x}
    have hs_le : s ≤ x := sSup_le fun _ ha ↦ ha.2
    have hx_ne_bot : x ≠ ⊥ := by
      rintro rfl
      refine hx (le_antisymm hs_le bot_le)
    obtain rfl | ⟨a₀, ha₀, ha₀x⟩ := eq_bot_or_exists_atom_le x
    · exact (hx_ne_bot rfl).elim
    have hs_ne_bot : s ≠ ⊥ :=
      (ha₀.bot_lt.trans_le (le_sSup (s := {a : α | IsAtom a ∧ a ≤ x}) ⟨ha₀, ha₀x⟩)).ne'
    have : Fact ((⊥ : α) ≤ x) := ⟨bot_le⟩
    let : DecidablePred (· ∈ Set.Icc (⊥ : α) x) := Classical.decPred _
    let s' : Set.Icc (⊥ : α) x := ⟨s, bot_le, hs_le⟩
    have hs'_ne_bot : s' ≠ ⊥ := fun h ↦ hs_ne_bot (congr_arg Subtype.val h)
    have hW := sum_filter_sup_eq_top_mu_bot_eq_zero (𝕜 := 𝕜) hs'_ne_bot
    have hsingle :
        ∑ y ∈ Finset.Icc (⊥ : Set.Icc (⊥ : α) x) ⊤ with y ⊔ s' = ⊤,
            mu 𝕜 (⊥ : Set.Icc (⊥ : α) x) y =
          mu 𝕜 (⊥ : Set.Icc (⊥ : α) x) ⊤ := by
      refine Finset.sum_eq_single ⊤ (fun y hy hy_ne ↦ ?_) (fun hnot ↦ ?_)
      · have hy_sup : y.1 ⊔ s = x := congr_arg Subtype.val (Finset.mem_filter.mp hy).2
        have hy_lt : y.1 < x :=
          y.2.2.lt_of_ne fun heq ↦ hy_ne (Subtype.ext heq)
        rw [mu_subtype_Icc]
        by_cases hys : sSup {a : α | IsAtom a ∧ a ≤ y.1} = y.1
        · have hy_le_s : y.1 ≤ s := by
            rw [← hys]
            exact sSup_le fun a ha ↦ le_sSup ⟨ha.1, ha.2.trans y.2.2⟩
          exact (hx ((sup_eq_right.mpr hy_le_s).symm.trans hy_sup)).elim
        · have hlt : (Finset.Icc (⊥ : α) y.1).card < n := by
            rw [← hn]
            exact Finset.card_lt_card (Finset.Icc_ssubset_Icc_right bot_le le_rfl hy_lt)
          exact ih _ hlt hys rfl
      · exact (hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨bot_le, le_rfl⟩, top_sup_eq _⟩)).elim
    rw [hsingle, mu_subtype_Icc] at hW
    exact hW

/-- In any locally finite complete lattice $\alpha$ and associative unital ring $\mathbb{k}$, if
$x \in \alpha$ does not lie below the supremum of all atoms of $\alpha$, then
$\mu_{\mathbb{k}}(\bot, x) = 0$. -/
theorem mu_bot_eq_zero_of_not_le_sSup_atoms {x : α}
    (hx : ¬ x ≤ sSup {a : α | IsAtom a}) :
    mu 𝕜 ⊥ x = 0 :=
  mu_bot_eq_zero_of_sSup_atoms_ne fun heq ↦
    hx (heq ▸ sSup_le_sSup fun _ ha ↦ ha.1)

/-- **Hall's coatom-meet Möbius vanishing theorem**: in any locally finite complete lattice
$\alpha$ and associative unital ring $\mathbb{k}$, if $x \in \alpha$ is not equal to the infimum of
the coatoms above $x$, then $\mu_{\mathbb{k}}(x, \top) = 0$. -/
theorem mu_top_eq_zero_of_sInf_coatoms_ne {x : α}
    (hx : sInf {c : α | IsCoatom c ∧ x ≤ c} ≠ x) :
    mu 𝕜 x ⊤ = 0 := by
  rw [← mu_toDual 𝕜 ⊤ x]
  refine mu_bot_eq_zero_of_sSup_atoms_ne (α := αᵒᵈ) (x := OrderDual.toDual x) fun heq ↦ hx ?_
  refine le_antisymm ?_ (le_sInf fun _ hc ↦ hc.2)
  change OrderDual.toDual x ≤ OrderDual.toDual (sInf {c : α | IsCoatom c ∧ x ≤ c})
  rw [← heq]
  exact sSup_le fun a ha ↦ sInf_le ⟨ha.1, ha.2⟩

/-- **Hall–Rota radical Möbius vanishing theorem**: in any locally finite complete lattice $\alpha$
and associative unital ring $\mathbb{k}$, if $\mathrm{Order.radical}\, \alpha \not\le x$, then
$\mu_{\mathbb{k}}(x, \top) = 0$. -/
theorem mu_top_eq_zero_of_not_radical_le {x : α}
    (hx : ¬ Order.radical α ≤ x) :
    mu 𝕜 x ⊤ = 0 :=
  mu_top_eq_zero_of_sInf_coatoms_ne fun heq ↦
    hx (heq ▸ le_sInf fun _ hc ↦ Order.radical_le_coatom hc.1)

end HallRadicalVanishing

end IncidenceAlgebra

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section SubspaceMobiusWitnesses

open scoped Submodule

/-- Concrete geometric non-vacuity witness: the integer Euler characteristic
$\chi_{\mathbb{Z}}(\mathrm{Submodule}\, \mathbb{F}_2\, \mathbb{F}_2^3) = \mu_{\mathbb{Z}}(\bot,
\top)$ of the subspace lattice of $\mathbb{F}_2^3$ equals $(-1)^3 \cdot 2^{\binom{3}{2}} = -8$. -/
theorem IncidenceAlgebra.eulerChar_submodule_zmod_two_fin_three
    [DecidableEq (Submodule (ZMod 2) (Fin 3 → ZMod 2))] :
    IncidenceAlgebra.eulerChar ℤ (Submodule (ZMod 2) (Fin 3 → ZMod 2)) = -8 := by
  rw [IncidenceAlgebra.eulerChar_submodule, Nat.card_zmod, Module.finrank_fin_fun]
  decide

private lemma top_fin_three : (⊤ : Fin 3) = 2 :=
  le_antisymm (Fin.le_last _) le_top

/-- On the three-element chain `Fin 3`, the lattice radical `Order.radical (Fin 3)` (the infimum of
coatoms) equals `1`. -/
theorem Order.radical_fin_three : Order.radical (Fin 3) = 1 := by
  have h1 : IsCoatom (1 : Fin 3) :=
    ⟨by rw [top_fin_three]; decide, fun b hb ↦ by rw [top_fin_three]; fin_cases b <;> simp_all⟩
  refine le_antisymm (Order.radical_le_coatom h1) (le_iInf₂ fun c hc ↦ ?_)
  fin_cases c
  · have htop := hc.2 1 (by decide)
    rw [top_fin_three] at htop
    exact absurd htop (by decide)
  · decide
  · decide

/-- Radical-vanishing witness on `Fin 3`: since `Order.radical (Fin 3) = 1 ¬≤ 0`,
`IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le` gives `IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0`.
-/
theorem IncidenceAlgebra.mu_fin_three_zero_two :
    IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0 := by
  rw [← top_fin_three]
  refine IncidenceAlgebra.mu_top_eq_zero_of_not_radical_le ?_
  rw [Order.radical_fin_three]
  decide

/-- Hypothesis-sharpness witness on `Fin 3`: at `x = 1`, where `Order.radical (Fin 3) = 1 ≤ 1`
holds, `IncidenceAlgebra.mu ℤ (1 : Fin 3) 2 = -1 ≠ 0`. -/
theorem IncidenceAlgebra.mu_fin_three_one_two :
    IncidenceAlgebra.mu ℤ (1 : Fin 3) 2 = -1 := by
  have hIco : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
  rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (by decide), hIco, Finset.sum_singleton,
    IncidenceAlgebra.mu_self]

end SubspaceMobiusWitnesses
