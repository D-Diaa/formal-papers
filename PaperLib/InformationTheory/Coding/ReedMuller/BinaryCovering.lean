/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.GeneralizedCovering.PlotkinSum
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction

import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Binary Reed–Muller Plotkin Decomposition and High-Order Covering Radii

This module develops the structural and covering-radius theory of binary Reed–Muller codes
$\mathcal{R}_2(r, m)$ (`TauCeti.reedMullerCode (ZMod 2) r m`) on $\mathbb{F}_2^m$, proved
unconditionally under standard Lean axioms:

1. **Binary dimension and extreme orders**: exact binomial-sum dimension
   $\dim_{\mathbb{F}_2} \mathcal{R}_2(r, m) = \sum_{j = 0}^{r} \binom{m}{j}$, identification of
   $\mathcal{R}_2(0, m)$ with `TauCeti.repetitionCode`, and $\mathcal{R}_2(r, m) = \top$ for
   $r \ge m$.
2. **Plotkin $(u, u + v)$ decomposition and minimum distance**: coordinate splitting
   `CodingTheory.binaryCubeSplitEquiv` along the last coordinate $x_m \in \{0, 1\}$, reindexing
   isomorphism $\mathcal{R}_2(r, m + 1) \cong \mathcal{R}_2(r, m) \boxplus_{\mathrm{P}}
   \mathcal{R}_2(r - 1, m)$ for all $r \in \mathbb{Z}$, recursive covering-radius subadditivity,
   and exact minimum distance $d_{\mathrm{H}}(\mathcal{R}_2(r, m)) = 2^{m - r}$ for $0 \le r \le m$.
3. **Extended binary Hamming identification**: $\mathcal{R}_2(1, m) = (\mathcal{H}_m^*)^\perp$ and
   $\mathcal{R}_2(m - 2, m) = \mathcal{H}_m^*$ (`TauCeti.extendedBinaryHammingCode`), yielding
   minimum distance $4$ ($m \ge 2$) and covering radius $2$ ($m \ge 1$).
4. **McLoughlin and Cohen–Litsyn high-order covering radius bounds**: McLoughlin's bound
   $R(\mathcal{R}_2(m - 3, m)) \le m + 2$ via quadratic syndrome duality and symplectic bivector
   reduction over $\mathbb{F}_2$, the Cohen–Litsyn polynomial bound
   $R(\mathcal{R}_2(m - s, m)) \le \frac{m^{s - 2}}{(s - 2)!} + C_s m^{s - 3}$ for every $s \ge 3$
   and $m \ge s$, and concrete $m = 3$ witnesses.

## Main definitions

* `CodingTheory.binaryCubeSplitEquiv`, `CodingTheory.binaryCubeSplitEquivPred`: coordinate-splitting
  equivalences $\mathbb{F}_2^m \oplus \mathbb{F}_2^m \simeq \mathbb{F}_2^{m + 1}$ and
  $\mathbb{F}_2^{m - 1} \oplus \mathbb{F}_2^{m - 1} \simeq \mathbb{F}_2^m$.
* `CodingTheory.quadVec`, `CodingTheory.wedgeVec`, `CodingTheory.symplecticStep`,
  `CodingTheory.wedgePairsAux`, `CodingTheory.accQuadVecList`,
  `CodingTheory.reedMullerSubThreeLinQuadList`, `CodingTheory.reedMullerSubThreeSyndrome`,
  `CodingTheory.listIndicatorWord`, `CodingTheory.mcloughlinCoverReedMullerSubThree`: degree-$2$
  syndrome map, symplectic bivector elimination, and constructive McLoughlin covering decoder for
  $\mathcal{R}_2(m - 3, m)$.

## Main results

* `CodingTheory.card_reducedExponentsOfSum_two`, `CodingTheory.finrank_reedMullerCode_zmod_two`,
  `CodingTheory.finrank_reedMullerCode_zmod_two_of_nonneg`,
  `CodingTheory.reedMullerCode_zero_eq_repetitionCode`,
  `CodingTheory.reedMullerCode_zmod_two_eq_top_of_le`.
* `CodingTheory.reindex_reedMullerCode_zmod_two_succ`,
  `CodingTheory.reindex_reedMullerCode_zmod_two_pred`,
  `CodingTheory.coveringRadius_reindex`,
  `CodingTheory.coveringRadius_reedMullerCode_zmod_two_succ_le`,
  `CodingTheory.hammingMinDist_reedMullerCode_zmod_two`.
* `CodingTheory.reedMullerCode_zmod_two_one_eq_euclideanDual_extendedBinaryHammingCode`,
  `CodingTheory.reedMullerCode_zmod_two_sub_two_eq_extendedBinaryHammingCode`,
  `CodingTheory.reedMullerCode_zmod_two_natSub_two_eq_extendedBinaryHammingCode`,
  `CodingTheory.hammingMinDist_reedMullerCode_zmod_two_sub_two`,
  `CodingTheory.coveringRadius_reedMullerCode_zmod_two_sub_two`.
* `CodingTheory.mcloughlinCoverReedMullerSubThree_mem`,
  `CodingTheory.hammingDist_mcloughlinCoverReedMullerSubThree_le`,
  `CodingTheory.coveringRadius_reedMullerCode_zmod_two_sub_three_le`,
  `CodingTheory.coveringRadius_reedMullerCode_zmod_two_natSub_three_le`,
  `CodingTheory.exists_coveringRadius_reedMullerCode_zmod_two_sub_le`,
  `CodingTheory.reedMullerCode_zmod_two_covering_witness_three`.

## References

* R. W. Hamming, *Error detecting and error correcting codes*, Bell Syst. Tech. J. **29** (1950),
  no. 2, 147–160, doi:10.1002/j.1538-7305.1950.tb00463.x.
* M. Plotkin, *Binary codes with specified minimum distance*, IRE Trans. Inform. Theory **6**
  (1960), 445–450, doi:10.1109/TIT.1960.1057584.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
* A. M. McLoughlin, *The covering radius of the $(m - 3)$rd order Reed Muller codes and a lower
  bound on the $(m - 4)$th order Reed Muller codes*, SIAM J. Appl. Math. **37** (1979), 419–422,
  doi:10.1137/0137032.
* G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland Mathematical
  Library, North-Holland, Amsterdam, 1997, doi:10.1016/S0924-6509(97)X8001-8.
* C. Carlet and S. Mesnager, *Improving the upper bounds on the covering radii of binary
  Reed–Muller codes*, IEEE Trans. Inform. Theory **53** (2007), doi:10.1109/TIT.2006.887494.
* C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press,
  2021, doi:10.1017/9781108606806, ISBN 978-1-108-47380-4.
-/

public section

open Function Matrix Submodule
open scoped BigOperators

namespace CodingTheory

open PaperLib.CodingTheory PaperLib.Submodule TauCeti

private lemma card_filter_eq_one_of_lt_two {m : ℕ} {i : Fin m → ℕ} (hlt : ∀ k, i k < 2) :
    (Finset.univ.filter fun k : Fin m ↦ i k = 1).card = ∑ k : Fin m, i k := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by have := hlt k; split_ifs <;> omega

private lemma monomialFun_zmod_two_eq_prod_filter {m : ℕ} {i : Fin m → ℕ} (hlt : ∀ k, i k < 2)
    (x : Fin m → ZMod 2) :
    monomialFun (ZMod 2) i x = ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ i k = 1), x k := by
  rw [monomialFun_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases (by have := hlt k; omega : i k = 0 ∨ i k = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### 1. Binary Reed–Muller dimension and extreme orders -/

section DimensionAndExtremes

/-- The number of $2$-reduced exponent tuples in $m$ variables of exact sum $j$ is
$\binom{m}{j}$. -/
@[simp]
theorem card_reducedExponentsOfSum_two (m j : ℕ) :
    (reducedExponentsOfSum 2 m j).card = m.choose j := by
  have hbij : (reducedExponentsOfSum 2 m j).card =
      ((Finset.univ : Finset (Fin m)).powersetCard j).card := by
    refine Finset.card_bij (fun i _ ↦ Finset.univ.filter fun k : Fin m ↦ i k = 1)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun S hS ↦ ?_)
    · rcases mem_reducedExponentsOfSum_iff.mp hi with ⟨hlt, hsum⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (card_filter_eq_one_of_lt_two hlt).trans hsum⟩
    · rcases mem_reducedExponentsOfSum_iff.mp hi₁ with ⟨hlt₁, _⟩
      rcases mem_reducedExponentsOfSum_iff.mp hi₂ with ⟨hlt₂, _⟩
      funext k
      have hk : (i₁ k = 1) ↔ (i₂ k = 1) := by
        simpa [Finset.mem_filter] using Finset.ext_iff.mp heq k
      have h1 := hlt₁ k; have h2 := hlt₂ k; omega
    · rcases Finset.mem_powersetCard.mp hS with ⟨_, hcard⟩
      refine ⟨fun k ↦ if k ∈ S then 1 else 0, mem_reducedExponentsOfSum_iff.mpr
        ⟨fun _ ↦ by split_ifs <;> omega, by simp [hcard]⟩, by ext k; simp⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Binary Reed–Muller dimension**: for every $r, m \in \mathbb{N}$,
$\dim_{\mathbb{F}_2} \mathcal{R}_2(r, m) = \sum_{j = 0}^{r} \binom{m}{j}$ (note $\binom{m}{j} = 0$
when $j > m$). -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ j ∈ Finset.range (r + 1), m.choose j := by
  rw [finrank_reedMullerCode, ZMod.card 2]
  have hpart : ((reducedExponents 2 m).filter fun i ↦ (∑ k, i k : ℤ) ≤ (r : ℤ)) =
      (Finset.range (r + 1)).biUnion (reducedExponentsOfSum 2 m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
      mem_reducedExponents_iff, mem_reducedExponentsOfSum_iff, ← Nat.cast_sum, Int.ofNat_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨∑ k, i k, Nat.lt_succ_of_le h2, h1, rfl⟩,
      fun ⟨_, hj, h1, hsum⟩ ↦ ⟨h1, Nat.le_of_lt_succ (hsum.symm ▸ hj)⟩⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ ↦ card_reducedExponentsOfSum_two m j
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦ hne
      ((mem_reducedExponentsOfSum_iff.mp hi₁).2.symm.trans
        (mem_reducedExponentsOfSum_iff.mp hi₂).2)

/-- Integer-order form of `finrank_reedMullerCode_zmod_two` for `0 ≤ r`. -/
theorem finrank_reedMullerCode_zmod_two_of_nonneg {r : ℤ} (hr : 0 ≤ r) (m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) r m) =
      ∑ j ∈ Finset.range (r.toNat + 1), m.choose j := by
  conv_lhs => rw [← Int.toNat_of_nonneg hr]
  exact finrank_reedMullerCode_zmod_two r.toNat m

/-- **Order-$0$ Reed–Muller code**: over any finite field $F$, `reedMullerCode F 0 m` coincides
with the repetition code `repetitionCode F (Fin m → F)` of constant functions. -/
@[simp]
theorem reedMullerCode_zero_eq_repetitionCode {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    reedMullerCode F 0 m = repetitionCode F (Fin m → F) := by
  have hexp : (reducedExponentsLE (Fintype.card F) 0 m : Set (Fin m → ℕ)) = {0} := by
    ext i
    simp only [Finset.mem_coe, mem_reducedExponentsLE_iff, Set.mem_singleton_iff, ← Nat.cast_sum]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ Fintype.card_pos, by simp⟩⟩
    exact funext fun j ↦ Finset.sum_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (Int.ofNat_le.mp hle)) j (Finset.mem_univ j)
  rw [reedMullerCode_def, hexp, Set.image_singleton, monomialFun_zero]
  ext w; rw [Submodule.mem_span_singleton, mem_repetitionCode]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by ext x; simpa using congrFun ha x⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, by ext x; simpa using congrFun ha x⟩⟩

/-- When `(m : ℤ) ≤ r`, the binary Reed–Muller code `reedMullerCode (ZMod 2) r m` is the full word
space `⊤`. -/
theorem reedMullerCode_zmod_two_eq_top_of_le {r : ℤ} {m : ℕ} (hr : (m : ℤ) ≤ r) :
    reedMullerCode (ZMod 2) r m = ⊤ :=
  reedMullerCode_eq_top_of_le (ZMod 2) (by simpa [ZMod.card 2] using hr)

end DimensionAndExtremes

/-! ### 2. Plotkin $(u, u + v)$ decomposition and exact minimum distance -/

section PlotkinAndMinDist

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a ha; decide

private lemma hammingNorm_single_le_one' {α : Type*} [Fintype α] [DecidableEq α]
    (z : α) (c : ZMod 2) : hammingNorm (Pi.single z c : α → ZMod 2) ≤ 1 := by
  rw [hammingNorm]
  refine (Finset.card_le_card (t := {z}) fun v hv ↦ Finset.mem_singleton.mpr ?_).trans (by simp)
  by_contra hne; simp [hne] at hv

/-- Coordinate-splitting equivalence $\mathbb{F}_2^m \oplus \mathbb{F}_2^m \simeq
\mathbb{F}_2^{m + 1}$ sending `.inl x'` to `Fin.snoc x' 0` and `.inr x'` to `Fin.snoc x' 1`. -/
@[expose]
def binaryCubeSplitEquiv (m : ℕ) :
    ((Fin m → ZMod 2) ⊕ (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) where
  toFun := Sum.elim (fun x' ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x' 0)
    (fun x' ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x' 1)
  invFun x := if x (Fin.last m) = 0 then .inl (Fin.init x) else .inr (Fin.init x)
  left_inv s := by cases s <;> simp
  right_inv x := by
    by_cases hx : x (Fin.last m) = 0
    · simp only [hx, ↓reduceIte, Sum.elim_inl]; conv_rhs => rw [← Fin.snoc_init_self x, hx]
    · simp only [hx, ↓reduceIte, Sum.elim_inr]
      conv_rhs => rw [← Fin.snoc_init_self x, zmod_two_eq_one_of_ne_zero hx]

/-- Definitional expansion of `CodingTheory.binaryCubeSplitEquiv`. -/
theorem binaryCubeSplitEquiv_def (m : ℕ) :
    (binaryCubeSplitEquiv m : ((Fin m → ZMod 2) ⊕ (Fin m → ZMod 2)) → (Fin (m + 1) → ZMod 2)) =
      Sum.elim (fun x' ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x' 0)
        (fun x' ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x' 1) := rfl

/-- Left-half evaluation of `CodingTheory.binaryCubeSplitEquiv` (`x_m = 0`). -/
@[simp, grind =]
theorem binaryCubeSplitEquiv_inl (m : ℕ) (x' : Fin m → ZMod 2) :
    binaryCubeSplitEquiv m (.inl x') = Fin.snoc (α := fun _ ↦ ZMod 2) x' 0 := rfl

/-- Right-half evaluation of `CodingTheory.binaryCubeSplitEquiv` (`x_m = 1`). -/
@[simp, grind =]
theorem binaryCubeSplitEquiv_inr (m : ℕ) (x' : Fin m → ZMod 2) :
    binaryCubeSplitEquiv m (.inr x') = Fin.snoc (α := fun _ ↦ ZMod 2) x' 1 := rfl

/-- Pointwise evaluation of `CodingTheory.binaryCubeSplitEquiv`. -/
theorem binaryCubeSplitEquiv_apply (m : ℕ) (s : (Fin m → ZMod 2) ⊕ (Fin m → ZMod 2)) :
    binaryCubeSplitEquiv m s =
      Sum.elim (fun x' ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x' 0)
        (fun x' ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x' 1) s := rfl

/-- Inverse evaluation of `CodingTheory.binaryCubeSplitEquiv` via `Fin.last` and `Fin.init`. -/
@[simp, grind =]
theorem binaryCubeSplitEquiv_symm_apply (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    (binaryCubeSplitEquiv m).symm x =
      if x (Fin.last m) = 0 then .inl (Fin.init x) else .inr (Fin.init x) := rfl

private lemma monomialFun_snoc {F : Type*} [CommSemiring F] {m : ℕ} (i' : Fin m → ℕ) (e : ℕ)
    (x' : Fin m → F) (b : F) :
    monomialFun F (Fin.snoc (α := fun _ ↦ ℕ) i' e) (Fin.snoc (α := fun _ ↦ F) x' b) =
      monomialFun F i' x' * b ^ e := by
  rw [monomialFun_apply, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, monomialFun_apply]

/-- **Plotkin $(u, u + v)$ decomposition of binary Reed–Muller codes**: for every $r \in \mathbb{Z}$
and $m \in \mathbb{N}$, reindexing $\mathcal{R}_2(r, m + 1)$ along `binaryCubeSplitEquiv m` yields
the Plotkin sum $\mathcal{R}_2(r, m) \boxplus_{\mathrm{P}} \mathcal{R}_2(r - 1, m)$. -/
@[simp]
theorem reindex_reedMullerCode_zmod_two_succ (r : ℤ) (m : ℕ) :
    reindex (reedMullerCode (ZMod 2) r (m + 1)) (binaryCubeSplitEquiv m) =
      plotkinSum (reedMullerCode (ZMod 2) r m) (reedMullerCode (ZMod 2) (r - 1) m) := by
  apply le_antisymm
  · rw [reindex_def, reedMullerCode_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp (by rwa [ZMod.card 2] at hi) with ⟨hlt, hsum⟩
    let i' : Fin m → ℕ := Fin.init i
    have hi'_red : i' ∈ reducedExponents (Fintype.card (ZMod 2)) m := by
      rw [ZMod.card 2, mem_reducedExponents_iff]; exact fun j ↦ hlt j.castSucc
    have hisnoc : Fin.snoc (α := fun _ ↦ ℕ) i' (i (Fin.last m)) = i := Fin.snoc_init_self i
    have hsum_split : (∑ j : Fin (m + 1), (i j : ℤ)) =
        (∑ j : Fin m, (i' j : ℤ)) + (i (Fin.last m) : ℤ) := by rw [Fin.sum_univ_castSucc]; rfl
    rcases (by have := hlt (Fin.last m); omega : i (Fin.last m) = 0 ∨ i (Fin.last m) = 1) with
      he0 | he1
    · have hmem : monomialFun (ZMod 2) i' ∈ reedMullerCode (ZMod 2) r m :=
        monomialFun_mem_reedMullerCode (ZMod 2) hi'_red (by omega)
      have hfun : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (binaryCubeSplitEquiv m))
          (monomialFun (ZMod 2) i) =
          Sum.elim (monomialFun (ZMod 2) i') (monomialFun (ZMod 2) i') := by
        funext s; cases s <;>
          dsimp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
            binaryCubeSplitEquiv_inl, binaryCubeSplitEquiv_inr, Sum.elim_inl, Sum.elim_inr] <;>
          rw [← hisnoc, he0, monomialFun_snoc, pow_zero, mul_one]
      rw [SetLike.mem_coe, LinearEquiv.coe_coe, hfun]
      exact sumElim_self_mem_plotkinSum _ hmem
    · have hmem : monomialFun (ZMod 2) i' ∈ reedMullerCode (ZMod 2) (r - 1) m :=
        monomialFun_mem_reedMullerCode (ZMod 2) hi'_red (by omega)
      have hfun : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (binaryCubeSplitEquiv m))
          (monomialFun (ZMod 2) i) =
          Sum.elim (0 : (Fin m → ZMod 2) → ZMod 2) (monomialFun (ZMod 2) i') := by
        funext s; cases s with
        | inl _ =>
          dsimp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
            binaryCubeSplitEquiv_inl, Sum.elim_inl, Pi.zero_apply]
          rw [← hisnoc, he1, monomialFun_snoc, pow_one, mul_zero]
        | inr _ =>
          dsimp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
            binaryCubeSplitEquiv_inr, Sum.elim_inr]
          rw [← hisnoc, he1, monomialFun_snoc, pow_one, mul_one]
      rw [SetLike.mem_coe, LinearEquiv.coe_coe, hfun]
      exact sumElim_zero_left_mem_plotkinSum _ hmem
  · intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinSum_iff_exists.mp hw
    have hsplit_add :
        Sum.elim u (u + v) = Sum.elim u u + Sum.elim (0 : (Fin m → ZMod 2) → ZMod 2) v := by
      funext s; cases s <;> simp
    rw [hsplit_add]
    have hsnoc_mem : ∀ (e : ℕ) (i' : Fin m → ℕ), e < 2 →
        i' ∈ reducedExponentsLE (Fintype.card (ZMod 2)) (r - (e : ℤ)) m →
        (monomialFun (ZMod 2) (Fin.snoc (α := fun _ ↦ ℕ) i' e) ∘ binaryCubeSplitEquiv m) ∈
          reindex (reedMullerCode (ZMod 2) r (m + 1)) (binaryCubeSplitEquiv m) := by
      intro e i' he hi'
      rcases mem_reducedExponentsLE_iff.mp (by rwa [ZMod.card 2] at hi') with ⟨hlt', hsum'⟩
      refine mem_reindex.mpr ⟨monomialFun (ZMod 2) (Fin.snoc (α := fun _ ↦ ℕ) i' e),
        monomialFun_mem_reedMullerCode (ZMod 2)
          (by rw [ZMod.card 2, mem_reducedExponents_iff]
              exact Fin.lastCases (by simpa using he) fun j ↦ by simp [hlt' j])
          (by rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega),
        fun _ ↦ rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · let L : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2]
          (((Fin m → ZMod 2) ⊕ (Fin m → ZMod 2)) → ZMod 2) :=
        { toFun := fun g ↦ Sum.elim g g, map_add' := fun _ _ ↦ by funext s; cases s <;> rfl
          map_smul' := fun _ _ ↦ by funext s; cases s <;> rfl }
      refine (show reedMullerCode (ZMod 2) r m ≤ (TauCeti.reindex _ _).comap L by
        rw [reedMullerCode_def, Submodule.span_le]; rintro _ ⟨i', hi', rfl⟩
        have hm0 := hsnoc_mem 0 i' (by omega) (by simpa using hi')
        suffices L (monomialFun (ZMod 2) i') =
            monomialFun (ZMod 2) (Fin.snoc (α := fun _ ↦ ℕ) i' 0) ∘ binaryCubeSplitEquiv m by
          simpa [Submodule.mem_comap, this] using hm0
        funext s; cases s <;> exact ((monomialFun_snoc i' 0 _ _).trans (mul_one _)).symm) hu
    · let R : ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2]
          (((Fin m → ZMod 2) ⊕ (Fin m → ZMod 2)) → ZMod 2) :=
        { toFun := fun g ↦ Sum.elim 0 g, map_add' := fun _ _ ↦ by funext s; cases s <;> simp
          map_smul' := fun _ _ ↦ by funext s; cases s <;> simp }
      refine (show reedMullerCode (ZMod 2) (r - 1) m ≤ (TauCeti.reindex _ _).comap R by
        rw [reedMullerCode_def, Submodule.span_le]; rintro _ ⟨i', hi', rfl⟩
        have hm1 := hsnoc_mem 1 i' (by omega) (by simpa using hi')
        suffices R (monomialFun (ZMod 2) i') =
            monomialFun (ZMod 2) (Fin.snoc (α := fun _ ↦ ℕ) i' 1) ∘ binaryCubeSplitEquiv m by
          simpa [Submodule.mem_comap, this] using hm1
        funext s; cases s with
        | inl x' => dsimp [R]; exact ((monomialFun_snoc i' 1 x' 0).trans (by simp)).symm
        | inr x' => dsimp [R]; exact ((monomialFun_snoc i' 1 x' 1).trans (mul_one _)).symm) hv

/-- Coordinate-splitting equivalence $\mathbb{F}_2^{m - 1} \oplus \mathbb{F}_2^{m - 1} \simeq
\mathbb{F}_2^m$ for $1 \le m$. -/
@[expose]
def binaryCubeSplitEquivPred {m : ℕ} (hm : 1 ≤ m) :
    ((Fin (m - 1) → ZMod 2) ⊕ (Fin (m - 1) → ZMod 2)) ≃ (Fin m → ZMod 2) :=
  (binaryCubeSplitEquiv (m - 1)).trans
    (Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hm)) (Equiv.refl (ZMod 2)))

/-- Definitional expansion of `CodingTheory.binaryCubeSplitEquivPred`. -/
theorem binaryCubeSplitEquivPred_def {m : ℕ} (hm : 1 ≤ m) :
    binaryCubeSplitEquivPred hm =
      (binaryCubeSplitEquiv (m - 1)).trans
        (Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hm)) (Equiv.refl (ZMod 2))) := rfl

/-- Natural-number degree/dimension form of the binary Reed–Muller Plotkin decomposition for
`1 ≤ r` and `1 ≤ m` (`m - 1` variables). -/
theorem reindex_reedMullerCode_zmod_two_pred {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (binaryCubeSplitEquivPred hm) =
      plotkinSum (reedMullerCode (ZMod 2) (r : ℤ) (m - 1))
        (reedMullerCode (ZMod 2) ((r - 1 : ℕ) : ℤ) (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have heq : binaryCubeSplitEquivPred (by omega : 1 ≤ k + 1) = binaryCubeSplitEquiv k := by
    ext s j; simp [binaryCubeSplitEquivPred_def, Equiv.arrowCongr]
  change reindex (reedMullerCode (ZMod 2) (r : ℤ) (k + 1))
      (binaryCubeSplitEquivPred (by omega : 1 ≤ k + 1)) =
    plotkinSum (reedMullerCode (ZMod 2) (r : ℤ) k)
      (reedMullerCode (ZMod 2) ((r - 1 : ℕ) : ℤ) k)
  rw [heq, show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega, reindex_reedMullerCode_zmod_two_succ]

private lemma coveringRadius_reindex_le {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    coveringRadius (reindex C e : Set (κ → F)) ≤ coveringRadius (C : Set (ι → F)) := by
  have hC_ne : (C : Set (ι → F)).Nonempty := ⟨0, C.zero_mem⟩
  rw [coveringRadius_le_iff ⟨0, (reindex C e).zero_mem⟩]; intro y
  obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf (y ∘ e.symm) hC_ne
  refine ⟨c ∘ e, mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩, mem_hammingBall.mpr ?_⟩
  have hbij : hammingDist (c ∘ e) y = hammingDist (y ∘ e.symm) c := by
    rw [hammingDist_comm (y ∘ e.symm) c, hammingDist, hammingDist]
    exact Finset.card_bij (fun j _ ↦ e j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Function.comp_apply] using (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [Function.comp_apply] using (Finset.mem_filter.mp hi).2⟩, e.apply_symm_apply i⟩)
  rw [hbij, hdist]; exact hammingDistInf_le_coveringRadius hC_ne (y ∘ e.symm)

/-- Relabelling coordinates via `TauCeti.reindex` preserves the covering radius. -/
theorem coveringRadius_reindex {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] (C : LinearCode F ι) (e : κ ≃ ι) :
    coveringRadius (reindex C e : Set (κ → F)) = coveringRadius (C : Set (ι → F)) :=
  le_antisymm (coveringRadius_reindex_le C e)
    (by simpa [reindex_reindex, Equiv.symm_trans_self] using
      coveringRadius_reindex_le (reindex C e) e.symm)

/-- **Plotkin covering-radius recurrence for binary Reed–Muller codes**: for all $r \in \mathbb{Z}$
and $m \in \mathbb{N}$,
$R(\mathcal{R}_2(r, m + 1)) \le R(\mathcal{R}_2(r, m)) + R(\mathcal{R}_2(r - 1, m))$. -/
theorem coveringRadius_reedMullerCode_zmod_two_succ_le (r : ℤ) (m : ℕ) :
    coveringRadius (reedMullerCode (ZMod 2) r (m + 1) : Set ((Fin (m + 1) → ZMod 2) → ZMod 2)) ≤
      coveringRadius (reedMullerCode (ZMod 2) r m : Set ((Fin m → ZMod 2) → ZMod 2)) +
        coveringRadius (reedMullerCode (ZMod 2) (r - 1) m : Set ((Fin m → ZMod 2) → ZMod 2)) := by
  rw [← coveringRadius_reindex _ (binaryCubeSplitEquiv m), reindex_reedMullerCode_zmod_two_succ]
  exact coveringRadius_plotkinSum_le _ _

private lemma reedMullerCode_ne_bot_of_nonneg {F : Type*} [Field F] [Fintype F] {r : ℤ}
    (hr : 0 ≤ r) (m : ℕ) : reedMullerCode F r m ≠ ⊥ := by
  intro hbot
  have hmem : monomialFun F (0 : Fin m → ℕ) ∈ reedMullerCode F r m :=
    monomialFun_mem_reedMullerCode F
      (mem_reducedExponents_iff.mpr fun _ ↦ Fintype.card_pos) (by simp [hr])
  rw [hbot, Submodule.mem_bot] at hmem
  have h := congrFun hmem 0; simp at h

private lemma hammingMinDist_top_zmod_two {ι : Type*} [Fintype ι] [Nonempty ι] :
    (⊤ : Set (ι → ZMod 2)).hammingMinDist = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : ι → ZMod 2 := Pi.single i₀ 1
  have he0 : e ≠ 0 := fun h ↦ one_ne_zero (by simpa [e] using congrFun h i₀ : (1 : ZMod 2) = 0)
  refine le_antisymm
    ((Set.hammingMinDist_le (x := (0 : ι → ZMod 2)) (y := e) trivial trivial he0.symm).trans
      (by rw [hammingDist_zero_left]; exact hammingNorm_single_le_one' i₀ 1))
    ((Set.le_hammingMinDist_iff ⟨0, trivial, e, trivial, he0.symm⟩).mpr fun _ _ _ _ hxy ↦
      Nat.succ_le_of_lt (hammingDist_pos.mpr hxy))

/-- **Exact minimum distance of binary Reed–Muller codes**: for every `0 ≤ r ≤ m`,
`d_H(RM_2(r, m)) = 2 ^ (m - r)`. -/
theorem hammingMinDist_reedMullerCode_zmod_two {r m : ℕ} (hr : r ≤ m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist =
      2 ^ (m - r) := by
  induction m generalizing r with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    simp [reedMullerCode_zero_eq_repetitionCode]
  | succ m ih =>
    rcases r with _ | k
    · rw [Nat.cast_zero, reedMullerCode_zero_eq_repetitionCode, hammingMinDist_repetitionCode,
        Nat.sub_zero]
      simp [ZMod.card 2]
    · by_cases hkm : k + 1 = m + 1
      · rw [hkm, reedMullerCode_zmod_two_eq_top_of_le le_rfl, Nat.sub_self, pow_zero,
          Submodule.top_coe]
        exact hammingMinDist_top_zmod_two
      · have hle : k + 1 ≤ m := by omega
        rw [← hammingMinDist_reindex _ (binaryCubeSplitEquiv m),
          reindex_reedMullerCode_zmod_two_succ,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
          hammingMinDist_plotkinSum (reedMullerCode_ne_bot_of_nonneg (by positivity) m)
            (reedMullerCode_ne_bot_of_nonneg (by positivity) m),
          ih hle, ih (by omega : k ≤ m),
          show 2 * 2 ^ (m - (k + 1)) = 2 ^ (m - k) by
            rw [← pow_succ', show m - k = m - (k + 1) + 1 by omega],
          min_self, Nat.succ_sub_succ_eq_sub]

end PlotkinAndMinDist

/-! ### 3. First-order Reed–Muller and extended binary Hamming identification -/

section ExtendedHamming

/-- **First-order binary Reed–Muller code as $(\mathcal{H}_m^*)^\perp$**: for every
$m \in \mathbb{N}$, `reedMullerCode (ZMod 2) 1 m` equals the Euclidean dual of
`extendedBinaryHammingCode m`. -/
theorem reedMullerCode_zmod_two_one_eq_euclideanDual_extendedBinaryHammingCode (m : ℕ) :
    reedMullerCode (ZMod 2) 1 m = (extendedBinaryHammingCode m).euclideanDual := by
  apply le_antisymm
  · rw [reedMullerCode_def, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, ZMod.card 2, mem_reducedExponentsLE_iff, ← Nat.cast_sum] at hi
    rcases hi with ⟨hlt, hsum⟩
    rw [SetLike.mem_coe, mem_euclideanDual_extendedBinaryHammingCode_iff]
    have hcard := card_filter_eq_one_of_lt_two hlt
    rcases (by omega : (Finset.univ.filter fun j : Fin m ↦ i j = 1).card = 0 ∨
        (Finset.univ.filter fun j : Fin m ↦ i j = 1).card = 1) with hs0 | hs1
    · refine ⟨0, 1, funext fun x ↦ ?_⟩
      rw [monomialFun_zmod_two_eq_prod_filter hlt, Finset.card_eq_zero.mp hs0,
        Finset.prod_empty, zero_dotProduct, zero_add]
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hs1
      refine ⟨Pi.single j₀ 1, 0, funext fun x ↦ ?_⟩
      rw [monomialFun_zmod_two_eq_prod_filter hlt, hj₀, Finset.prod_singleton, add_zero,
        dotProduct, Fintype.sum_eq_single j₀] <;> simp +contextual
  · intro u hu
    obtain ⟨a, c, rfl⟩ := mem_euclideanDual_extendedBinaryHammingCode_iff.mp hu
    have hu_eq : (fun x : Fin m → ZMod 2 ↦ dotProduct a x + c) =
        (∑ j : Fin m, a j • monomialFun (ZMod 2) (Pi.single j 1)) +
          c • monomialFun (ZMod 2) 0 := by
      funext x
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        monomialFun_zero, Pi.one_apply, mul_one, dotProduct]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [monomialFun_apply, Fintype.prod_eq_single j] <;> simp +contextual
    rw [hu_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (r := 1)
        (by simp)))
    refine monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (r := 1) ?_
    rw [Fintype.sum_eq_single j] <;> simp +contextual

/-- **Identification of $\mathcal{R}_2(m - 2, m)$ with the extended binary Hamming code**: for every
$m \in \mathbb{N}$, `reedMullerCode (ZMod 2) ((m : ℤ) - 2) m = extendedBinaryHammingCode m`. -/
theorem reedMullerCode_zmod_two_sub_two_eq_extendedBinaryHammingCode (m : ℕ) :
    reedMullerCode (ZMod 2) ((m : ℤ) - 2) m = extendedBinaryHammingCode m := by
  have hdual := congrArg Submodule.euclideanDual
    (reedMullerCode_zmod_two_one_eq_euclideanDual_extendedBinaryHammingCode m)
  rw [euclideanDual_reedMullerCode, ZMod.card 2, Submodule.euclideanDual_euclideanDual] at hdual
  convert hdual using 2; ring

/-- Natural-number degree form of `reedMullerCode_zmod_two_sub_two_eq_extendedBinaryHammingCode`
for `2 ≤ m`. -/
theorem reedMullerCode_zmod_two_natSub_two_eq_extendedBinaryHammingCode {m : ℕ} (hm : 2 ≤ m) :
    reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m = extendedBinaryHammingCode m := by
  rw [Nat.cast_sub hm, Nat.cast_ofNat, reedMullerCode_zmod_two_sub_two_eq_extendedBinaryHammingCode]

/-- For `2 ≤ m`, `reedMullerCode (ZMod 2) ((m : ℤ) - 2) m` has minimum Hamming distance `4`. -/
theorem hammingMinDist_reedMullerCode_zmod_two_sub_two {m : ℕ} (hm : 2 ≤ m) :
    (reedMullerCode (ZMod 2) ((m : ℤ) - 2) m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist =
      4 := by
  rw [reedMullerCode_zmod_two_sub_two_eq_extendedBinaryHammingCode,
    hammingMinDist_extendedBinaryHammingCode hm]

/-- For `1 ≤ m`, `reedMullerCode (ZMod 2) ((m : ℤ) - 2) m` has exact covering radius `2`. -/
theorem coveringRadius_reedMullerCode_zmod_two_sub_two {m : ℕ} (hm : 1 ≤ m) :
    coveringRadius (reedMullerCode (ZMod 2) ((m : ℤ) - 2) m : Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 := by
  rw [reedMullerCode_zmod_two_sub_two_eq_extendedBinaryHammingCode,
    coveringRadius_extendedBinaryHammingCode hm]

end ExtendedHamming

/-! ### 4. McLoughlin and Cohen–Litsyn high-order covering radius bounds -/

section McLoughlinAndCohenLitsyn

private lemma zmod_two_add_self' (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma vec_zmod_two_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 :=
  funext fun i ↦ zmod_two_add_self' (v i)

private lemma mat_zmod_two_add_self {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) : B + B = 0 :=
  Matrix.ext fun i j ↦ zmod_two_add_self' (B i j)

private def IsAltZModTwo {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  B.IsSymm ∧ ∀ i, B i i = 0

private lemma IsAltZModTwo.add {m : ℕ} {B₁ B₂ : Matrix (Fin m) (Fin m) (ZMod 2)}
    (h₁ : IsAltZModTwo B₁) (h₂ : IsAltZModTwo B₂) : IsAltZModTwo (B₁ + B₂) :=
  ⟨h₁.1.add h₂.1, fun i ↦ by simp [h₁.2 i, h₂.2 i]⟩

/-- Exterior-square alternating matrix `v ∧ v` over $\mathbb{F}_2$ with off-diagonal entries
`v i * v j` (`i ≠ j`) and zero diagonal. -/
@[expose]
def quadVec {m : ℕ} (v : Fin m → ZMod 2) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else v i * v j

/-- Alternating wedge matrix `u ∧ v` over $\mathbb{F}_2$ with entries `u i * v j + v i * u j`. -/
@[expose]
def wedgeVec {m : ℕ} (u v : Fin m → ZMod 2) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦ u i * v j + v i * u j

private lemma isAltZModTwo_quadVec {m : ℕ} (v : Fin m → ZMod 2) : IsAltZModTwo (quadVec v) :=
  ⟨Matrix.IsSymm.ext fun i j ↦ by by_cases hij : i = j <;> simp [quadVec, hij, eq_comm, mul_comm],
    fun i ↦ by simp [quadVec]⟩

private lemma isAltZModTwo_wedgeVec {m : ℕ} (u v : Fin m → ZMod 2) :
    IsAltZModTwo (wedgeVec u v) :=
  ⟨Matrix.IsSymm.ext fun _ _ ↦ by simp [wedgeVec, add_comm, mul_comm],
    fun i ↦ by simp [wedgeVec, mul_comm (v i) (u i), zmod_two_add_self']⟩

private lemma quadVec_zero (m : ℕ) : quadVec (0 : Fin m → ZMod 2) = 0 := by ext; simp [quadVec]

private lemma quadVec_step_wedge {m : ℕ} (f g w : Fin m → ZMod 2) :
    quadVec (f + w) + quadVec (g + w) = quadVec (f + g + w) + quadVec w + wedgeVec f g := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [quadVec, wedgeVec, mul_comm (g i) (f i), zmod_two_add_self']
  · simp only [quadVec, wedgeVec, Matrix.add_apply, Matrix.of_apply, hij, ↓reduceIte, Pi.add_apply]
    generalize f i = a; generalize f j = b; generalize g i = c
    generalize g j = e; generalize w i = x; generalize w j = y; revert a b c e x y; decide

private def activeRows {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) : Finset (Fin m) :=
  Finset.univ.filter fun r : Fin m ↦ B.row r ≠ 0

private lemma mem_activeRows_iff {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)} {r : Fin m} :
    r ∈ activeRows B ↔ ∃ s : Fin m, B r s ≠ 0 := by
  simp [activeRows, Function.ne_iff]

/-- Single symplectic elimination step on row `i` of an alternating binary matrix `B`. -/
@[expose]
def symplecticStep {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2)) (i : Fin m) :
    Option ((Fin m → ZMod 2) × (Fin m → ZMod 2)) :=
  match (List.finRange m).find? fun j ↦ B i j ≠ 0 with
  | none => none
  | some j => some (fun r ↦ B r i, fun r ↦ B r j)

private lemma symplecticStep_none {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)} {i : Fin m}
    (h : symplecticStep B i = none) : i ∉ activeRows B := by
  dsimp [symplecticStep] at h
  cases hfind : (List.finRange m).find? (fun j ↦ B i j ≠ 0) with
  | some j => rw [hfind] at h; cases h
  | none =>
    rw [mem_activeRows_iff, not_exists]
    intro j
    have hj := List.find?_eq_none.mp hfind j (List.mem_finRange j)
    simpa using hj

private lemma symplecticStep_some {m : ℕ} {B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : IsAltZModTwo B) {i : Fin m} {cp cq : Fin m → ZMod 2}
    (h : symplecticStep B i = some (cp, cq)) :
    IsAltZModTwo (B + wedgeVec cp cq) ∧ i ∉ activeRows (B + wedgeVec cp cq) ∧
      activeRows (B + wedgeVec cp cq) ⊆ activeRows B ∧
      (activeRows (B + wedgeVec cp cq)).card + 2 ≤ (activeRows B).card := by
  dsimp [symplecticStep] at h
  cases hfind : (List.finRange m).find? (fun j ↦ B i j ≠ 0) with
  | none => rw [hfind] at h; cases h
  | some j =>
    rw [hfind] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hbij_ne : B i j ≠ 0 := by simpa using List.find?_some hfind
    have hbij1 : B i j = 1 := zmod_two_eq_one_of_ne_zero hbij_ne
    have hbji1 : B j i = 1 := (hB.1.apply j i).symm.trans hbij1
    have hij : i ≠ j := fun heq ↦ hbij_ne (heq ▸ hB.2 i)
    set B' := B + wedgeVec (fun r ↦ B r i) (fun r ↦ B r j)
    have hi_not : i ∉ activeRows B' := by
      rw [mem_activeRows_iff, not_exists]
      intro s
      simp only [B', wedgeVec, Matrix.add_apply, Matrix.of_apply, hB.2 i, hbij1, zero_mul,
        one_mul, zero_add]
      rw [hB.1.apply s i, zmod_two_add_self']; simp
    have hj_not : j ∉ activeRows B' := by
      rw [mem_activeRows_iff, not_exists]
      intro s
      simp only [B', wedgeVec, Matrix.add_apply, Matrix.of_apply, hbji1, hB.2 j, one_mul,
        zero_mul, add_zero]
      rw [hB.1.apply s j, zmod_two_add_self']; simp
    have hsub : activeRows B' ⊆ ((activeRows B).erase i).erase j := by
      intro r hr
      have hri : r ≠ i := fun heq ↦ hi_not (heq ▸ hr)
      have hrj : r ≠ j := fun heq ↦ hj_not (heq ▸ hr)
      refine Finset.mem_erase.mpr ⟨hrj, Finset.mem_erase.mpr ⟨hri, ?_⟩⟩
      by_contra hrB
      have hzero_row : ∀ s : Fin m, B r s = 0 := fun s ↦ by
        by_contra hrs
        exact hrB (mem_activeRows_iff.mpr ⟨s, hrs⟩)
      rcases mem_activeRows_iff.mp hr with ⟨s, hs⟩
      apply hs
      simp [B', wedgeVec, hzero_row s, hzero_row i, hzero_row j]
    have hi_mem : i ∈ activeRows B := mem_activeRows_iff.mpr ⟨j, hbij_ne⟩
    have hj_mem : j ∈ (activeRows B).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, mem_activeRows_iff.mpr ⟨i, by rw [hbji1]; decide⟩⟩
    have hcard_le : (activeRows B').card ≤ (((activeRows B).erase i).erase j).card :=
      Finset.card_le_card hsub
    have hcard_i : ((activeRows B).erase i).card + 1 = (activeRows B).card :=
      Finset.card_erase_add_one hi_mem
    have hcard_j : (((activeRows B).erase i).erase j).card + 1 = ((activeRows B).erase i).card :=
      Finset.card_erase_add_one hj_mem
    exact ⟨hB.add (isAltZModTwo_wedgeVec _ _), hi_not,
      hsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), by omega⟩

/-- Recursive symplectic pair decomposition of an alternating binary matrix `B`. -/
@[expose]
def wedgePairsAux {m : ℕ} :
    List (Fin m) → Matrix (Fin m) (Fin m) (ZMod 2) →
      List ((Fin m → ZMod 2) × (Fin m → ZMod 2))
  | [], _ => []
  | i :: is, B =>
    match symplecticStep B i with
    | none => wedgePairsAux is B
    | some (cp, cq) => (cp, cq) :: wedgePairsAux is (B + wedgeVec cp cq)

private lemma wedgePairsAux_spec {m : ℕ} (is : List (Fin m))
    (B : Matrix (Fin m) (Fin m) (ZMod 2)) (hB : IsAltZModTwo B) :
    let ps := wedgePairsAux is B
    2 * ps.length ≤ (activeRows B).card ∧
      activeRows (B + (ps.map fun p ↦ wedgeVec p.1 p.2).sum) ⊆ activeRows B ∧
      ∀ r ∈ is, r ∉ activeRows (B + (ps.map fun p ↦ wedgeVec p.1 p.2).sum) := by
  induction is generalizing B with
  | nil => simp [wedgePairsAux]
  | cons i is ih =>
    dsimp [wedgePairsAux]
    cases hstep : symplecticStep B i with
    | none =>
      rcases ih B hB with ⟨hlen, hsub, hmem⟩
      refine ⟨hlen, hsub, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fun hri ↦ symplecticStep_none hstep (hsub hri)
      · exact hmem r hr
    | some p =>
      rcases symplecticStep_some hB hstep with ⟨hB', hi_not, hsub', hcard'⟩
      rcases ih (B + wedgeVec p.1 p.2) hB' with ⟨hlen, hsub, hmem⟩
      have hrem : B + ((p :: wedgePairsAux is (B + wedgeVec p.1 p.2)).map
          fun q ↦ wedgeVec q.1 q.2).sum =
          (B + wedgeVec p.1 p.2) + ((wedgePairsAux is (B + wedgeVec p.1 p.2)).map
            fun q ↦ wedgeVec q.1 q.2).sum := by
        simp [add_assoc]
      rw [hrem]
      refine ⟨by simp only [List.length_cons]; omega, hsub.trans hsub', ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact fun hri ↦ hi_not (hsub hri)
      · exact hmem r hr

private lemma wedgePairsAux_finRange_eq {m : ℕ} (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hB : IsAltZModTwo B) :
    let ps := wedgePairsAux (List.finRange m) B
    2 * ps.length ≤ (activeRows B).card ∧
      (ps.map fun p ↦ wedgeVec p.1 p.2).sum = B := by
  rcases wedgePairsAux_spec (List.finRange m) B hB with ⟨hlen, _, hall⟩
  refine ⟨hlen, ?_⟩
  set S := ((wedgePairsAux (List.finRange m) B).map fun p ↦ wedgeVec p.1 p.2).sum
  have hzero : B + S = 0 := by
    ext r s
    by_contra hne
    have hnot : r ∉ activeRows (B + S) := hall r (List.mem_finRange r)
    exact hnot (mem_activeRows_iff.mpr ⟨s, hne⟩)
  calc S = (B + B) + S := by rw [mat_zmod_two_add_self, zero_add]
    _ = B + (B + S) := by rw [add_assoc]
    _ = B := by rw [hzero, add_zero]

/-- Telescoping vector accumulator converting a list of symplectic pairs into `2 d + 1` vectors
whose quadratic wedges sum to the original alternating form. -/
@[expose]
def accQuadVecList {m : ℕ} :
    List ((Fin m → ZMod 2) × (Fin m → ZMod 2)) →
      (Fin m → ZMod 2) × List (Fin m → ZMod 2)
  | [] => (0, [])
  | (f0, g0) :: rest =>
    let res := accQuadVecList rest
    (f0 + g0 + res.1, (f0 + res.1) :: (g0 + res.1) :: res.2)

private lemma accQuadVecList_spec {m : ℕ}
    (ps : List ((Fin m → ZMod 2) × (Fin m → ZMod 2))) :
    (accQuadVecList ps).2.length = 2 * ps.length ∧
      (accQuadVecList ps).2.sum = (accQuadVecList ps).1 ∧
      quadVec (accQuadVecList ps).1 + ((accQuadVecList ps).2.map quadVec).sum =
        (ps.map fun p ↦ wedgeVec p.1 p.2).sum := by
  induction ps with
  | nil => exact ⟨rfl, rfl, by simp [accQuadVecList, quadVec_zero]⟩
  | cons p ps ih =>
    rcases p with ⟨f0, g0⟩
    rcases ih with ⟨hlen, hsum, hquad⟩
    dsimp [accQuadVecList]
    refine ⟨by simp only [hlen]; omega, ?_, ?_⟩
    · simp only [hsum]; ext i; simp only [Pi.add_apply]
      generalize f0 i = a; generalize g0 i = b; generalize (accQuadVecList ps).1 i = c
      revert a b c; decide
    · simp only [List.map_cons, List.sum_cons]
      have hcancel : quadVec (f0 + g0 + (accQuadVecList ps).1) +
          (quadVec (f0 + (accQuadVecList ps).1) + (quadVec (g0 + (accQuadVecList ps).1) +
            ((accQuadVecList ps).2.map quadVec).sum)) =
          wedgeVec f0 g0 + (quadVec (accQuadVecList ps).1 +
            ((accQuadVecList ps).2.map quadVec).sum) := by
        rw [show quadVec (f0 + g0 + (accQuadVecList ps).1) +
            (quadVec (f0 + (accQuadVecList ps).1) + (quadVec (g0 + (accQuadVecList ps).1) +
              ((accQuadVecList ps).2.map quadVec).sum)) =
            quadVec (f0 + g0 + (accQuadVecList ps).1) +
              (quadVec (f0 + (accQuadVecList ps).1) + quadVec (g0 + (accQuadVecList ps).1)) +
              ((accQuadVecList ps).2.map quadVec).sum by abel,
          quadVec_step_wedge,
          show quadVec (f0 + g0 + (accQuadVecList ps).1) +
              (quadVec (f0 + g0 + (accQuadVecList ps).1) + quadVec (accQuadVecList ps).1 +
                wedgeVec f0 g0) + ((accQuadVecList ps).2.map quadVec).sum =
              (quadVec (f0 + g0 + (accQuadVecList ps).1) +
                quadVec (f0 + g0 + (accQuadVecList ps).1)) + wedgeVec f0 g0 +
                (quadVec (accQuadVecList ps).1 + ((accQuadVecList ps).2.map quadVec).sum) by abel,
          mat_zmod_two_add_self, zero_add]
      rw [hcancel, hquad]

/-- Symplectic normal-form vector list representing `(a, B) ∈ 𝔽₂^m × Λ²(𝔽₂^m)` as a sum of
`≤ |U| + 1` elementary degree-2 syndrome vectors `(v, v ∧ v)`. -/
@[expose]
def reedMullerSubThreeLinQuadList {m : ℕ} :
    ℕ → (Fin m → ZMod 2) → Matrix (Fin m) (Fin m) (ZMod 2) → List (Fin m → ZMod 2)
  | 0, _, B =>
    let res := accQuadVecList (wedgePairsAux (List.finRange m) B)
    res.1 :: res.2
  | fuel + 1, a, B =>
    match (List.finRange m).find? fun i ↦ a i ≠ 0 with
    | none =>
      let res := accQuadVecList (wedgePairsAux (List.finRange m) B)
      res.1 :: res.2
    | some i0 =>
      let v : Fin m → ZMod 2 := fun j ↦ if j = i0 then 1 else B i0 j
      v :: reedMullerSubThreeLinQuadList fuel (a + v) (B + quadVec v)

private lemma linQuadListFuel_base_spec {m : ℕ} (U : Finset (Fin m))
    (a : Fin m → ZMod 2) (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hB : IsAltZModTwo B) (ha0 : a = 0) (hB_supp : ∀ i j, j ∉ U → B i j = 0) :
    let res := accQuadVecList (wedgePairsAux (List.finRange m) B)
    (res.1 :: res.2).length ≤ U.card + 1 ∧
      (res.1 :: res.2).sum = a ∧
      ((res.1 :: res.2).map quadVec).sum = B := by
  rcases wedgePairsAux_finRange_eq B hB with ⟨hps_len, hps_eq⟩
  rcases accQuadVecList_spec (wedgePairsAux (List.finRange m) B) with ⟨hlen, hsum, hquad⟩
  have hact_sub : activeRows B ⊆ U := by
    intro r hr
    rcases mem_activeRows_iff.mp hr with ⟨s, hrs⟩
    by_contra hrU
    exact hrs ((hB.1.apply r s).symm.trans (hB_supp s r hrU))
  have hact_le : (activeRows B).card ≤ U.card := Finset.card_le_card hact_sub
  refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
  · simp only [List.sum_cons, hsum, vec_zmod_two_add_self, ha0]
  · simp only [List.map_cons, List.sum_cons, hquad, hps_eq]

private lemma linQuadListFuel_spec {m : ℕ} (fuel : ℕ) (U : Finset (Fin m))
    (a : Fin m → ZMod 2) (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hfuel : U.card ≤ fuel) (hB : IsAltZModTwo B)
    (ha_supp : ∀ i ∉ U, a i = 0) (hB_supp : ∀ i j, j ∉ U → B i j = 0) :
    let L := reedMullerSubThreeLinQuadList fuel a B
    L.length ≤ U.card + 1 ∧ L.sum = a ∧ (L.map quadVec).sum = B := by
  induction fuel generalizing U a B with
  | zero =>
    dsimp [reedMullerSubThreeLinQuadList]
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have ha0 : a = 0 := funext fun i ↦ ha_supp i (by simp [hU])
    exact linQuadListFuel_base_spec U a B hB ha0 hB_supp
  | succ fuel ih =>
    dsimp [reedMullerSubThreeLinQuadList]
    cases hfind : (List.finRange m).find? (fun i ↦ a i ≠ 0) with
    | none =>
      have ha0 : a = 0 := funext fun i ↦ by
        have hi := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simpa using hi
      exact linQuadListFuel_base_spec U a B hB ha0 hB_supp
    | some i0 =>
      have hai0 : a i0 ≠ 0 := by simpa using List.find?_some hfind
      have hai0_one : a i0 = 1 := zmod_two_eq_one_of_ne_zero hai0
      have hi0_U : i0 ∈ U := by
        by_contra hnot; exact hai0 (ha_supp i0 hnot)
      let v : Fin m → ZMod 2 := fun j ↦ if j = i0 then 1 else B i0 j
      let a' : Fin m → ZMod 2 := a + v
      let B' : Matrix (Fin m) (Fin m) (ZMod 2) := B + quadVec v
      let U' : Finset (Fin m) := U.erase i0
      have hB'_alt : IsAltZModTwo B' := hB.add (isAltZModTwo_quadVec v)
      have hv_out : ∀ j ∉ U, v j = 0 := fun j hj ↦ by
        simp [v, show j ≠ i0 from fun h ↦ hj (h ▸ hi0_U), hB_supp i0 j hj]
      have ha'_supp : ∀ i ∉ U', a' i = 0 := fun i hi ↦ by
        by_cases hii0 : i = i0
        · subst hii0; simp [a', v, hai0_one, zmod_two_add_self']
        · have hiU : i ∉ U := fun h ↦ hi (Finset.mem_erase.mpr ⟨hii0, h⟩)
          simp [a', ha_supp i hiU, hv_out i hiU]
      have hB'_supp : ∀ i j, j ∉ U' → B' i j = 0 := fun i j hj ↦ by
        have hrow_i0 : ∀ l : Fin m, B' i0 l = 0 := fun l ↦ by
          by_cases hl : i0 = l
          · subst hl; exact hB'_alt.2 i0
          · simp only [B', quadVec, Matrix.add_apply, Matrix.of_apply, hl, ↓reduceIte, v,
              Ne.symm hl, one_mul, zmod_two_add_self']
        by_cases hji0 : j = i0
        · subst hji0; exact (hB'_alt.1.apply j i).trans (hrow_i0 i)
        · have hjU : j ∉ U := fun h ↦ hj (Finset.mem_erase.mpr ⟨hji0, h⟩)
          by_cases hij : i = j
          · subst hij; exact hB'_alt.2 i
          · simp [B', quadVec, hij, hB_supp i j hjU, hv_out j hjU]
      have hU'_card : U'.card + 1 = U.card := Finset.card_erase_add_one hi0_U
      obtain ⟨hlen', hsum', hquad'⟩ := ih U' a' B' (by omega) hB'_alt ha'_supp hB'_supp
      change (v :: reedMullerSubThreeLinQuadList fuel a' B').length ≤ U.card + 1 ∧
        (v :: reedMullerSubThreeLinQuadList fuel a' B').sum = a ∧
        ((v :: reedMullerSubThreeLinQuadList fuel a' B').map quadVec).sum = B
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [List.sum_cons, hsum']; dsimp [a']; ext j; simp only [Pi.add_apply]
        generalize a j = x; generalize v j = y; revert x y; decide
      · rw [List.map_cons, List.sum_cons, hquad']; dsimp [B']; ext i j
        simp only [Matrix.add_apply]
        generalize B i j = x; generalize quadVec v i j = y; revert x y; decide

/-- Degree-2 syndrome map on $\mathbb{F}_2^{\mathbb{F}_2^m}$ into
$\mathbb{F}_2 \times \mathbb{F}_2^m \times \mathbb{F}_2^{m \times m}$ whose kernel is
$\mathcal{R}_2(m - 3, m) = \mathcal{R}_2(2, m)^\perp$. -/
@[expose]
def reedMullerSubThreeSyndrome (m : ℕ) :
    ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2]
      ZMod 2 × (Fin m → ZMod 2) × Matrix (Fin m) (Fin m) (ZMod 2) where
  toFun w := (∑ x, w x, fun p ↦ ∑ x, w x * x p, ∑ x, w x • quadVec x)
  map_add' a b := Prod.ext Finset.sum_add_distrib
    (Prod.ext (funext fun p ↦ by simp_rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]) (by simp_rw [Prod.snd_add, Pi.add_apply, add_smul,
        Finset.sum_add_distrib]))
  map_smul' c a := Prod.ext (by simp [Finset.mul_sum])
    (Prod.ext (funext fun p ↦ by simp [Finset.mul_sum, mul_assoc])
      (by simp only [Prod.smul_snd, Pi.smul_apply, Finset.smul_sum, smul_smul, RingHom.id_apply];
          rfl))

private lemma quadSyndrome_single {m : ℕ} (v : Fin m → ZMod 2) :
    reedMullerSubThreeSyndrome m (Pi.single v 1) = (1, v, quadVec v) := by
  dsimp [reedMullerSubThreeSyndrome]
  refine Prod.ext ?_ (Prod.ext (funext fun p ↦ ?_) ?_)
  · rw [Fintype.sum_eq_single v] <;> simp +contextual
  · dsimp only; rw [Fintype.sum_eq_single v] <;> simp +contextual
  · dsimp only; rw [Fintype.sum_eq_single v] <;> simp +contextual

private lemma isAltZModTwo_quadSyndrome_snd {m : ℕ} (w : (Fin m → ZMod 2) → ZMod 2) :
    IsAltZModTwo (reedMullerSubThreeSyndrome m w).2.2 := by
  dsimp [reedMullerSubThreeSyndrome]
  refine ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [(isAltZModTwo_quadVec x).1.apply i j]
  · simp [Matrix.sum_apply, (isAltZModTwo_quadVec _).2]

private lemma mem_reedMullerCode_zmod_two_sub_three_iff {m : ℕ}
    {w : (Fin m → ZMod 2) → ZMod 2} :
    w ∈ reedMullerCode (ZMod 2) ((m : ℤ) - 3) m ↔ reedMullerSubThreeSyndrome m w = 0 := by
  have hdual : reedMullerCode (ZMod 2) ((m : ℤ) - 3) m =
      (reedMullerCode (ZMod 2) 2 m).euclideanDual := by
    rw [euclideanDual_reedMullerCode, ZMod.card 2]; congr 1; ring
  rw [hdual, reedMullerCode_def, Submodule.mem_euclideanDual_span]
  constructor
  · intro hw
    refine Prod.ext ?_ (Prod.ext (funext fun p ↦ ?_) (Matrix.ext fun p q ↦ ?_))
    · simpa [dotProduct, monomialFun_zero, reedMullerSubThreeSyndrome] using
        hw ⟨0, by simp [ZMod.card 2], rfl⟩
    · let ip : Fin m → ℕ := Pi.single p 1
      have hip : ip ∈ reducedExponentsLE (Fintype.card (ZMod 2)) 2 m := by
        rw [ZMod.card 2, mem_reducedExponentsLE_iff]
        refine ⟨fun k ↦ by by_cases h : k = p <;> simp [ip, h],
          by rw [Fintype.sum_eq_single p] <;> simp +contextual [ip]⟩
      have hp := hw ⟨ip, hip, rfl⟩
      rw [show monomialFun (ZMod 2) ip = fun x ↦ x p from funext fun x ↦ by
        rw [monomialFun_apply, Fintype.prod_eq_single p] <;> simp +contextual [ip]] at hp
      simpa [dotProduct, reedMullerSubThreeSyndrome, mul_comm] using hp
    · by_cases hpq : p = q
      · subst hpq; exact (isAltZModTwo_quadSyndrome_snd w).2 p
      · let ipq : Fin m → ℕ := fun k ↦ if k = p ∨ k = q then 1 else 0
        have hipq_lt : ∀ k, ipq k < 2 := fun k ↦ by dsimp [ipq]; split_ifs <;> omega
        have hf : (Finset.univ.filter fun k : Fin m ↦ ipq k = 1) = {p, q} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ipq,
            Finset.mem_insert, Finset.mem_singleton]; split_ifs with h <;> simp [h]
        have hipq : ipq ∈ reducedExponentsLE (Fintype.card (ZMod 2)) 2 m := by
          rw [ZMod.card 2, mem_reducedExponentsLE_iff, ← Nat.cast_sum]; refine ⟨hipq_lt, ?_⟩
          have := card_filter_eq_one_of_lt_two hipq_lt; rw [hf, Finset.card_pair hpq] at this; omega
        have hpq_orth := hw ⟨ipq, hipq, rfl⟩
        rw [show monomialFun (ZMod 2) ipq = fun x ↦ x p * x q from funext fun x ↦ by
          rw [monomialFun_zmod_two_eq_prod_filter hipq_lt, hf, Finset.prod_pair hpq]] at hpq_orth
        simpa [dotProduct, reedMullerSubThreeSyndrome, quadVec, hpq, Matrix.sum_apply, mul_comm]
          using hpq_orth
  · rintro h0 _ ⟨i, hi, rfl⟩
    have hc : ∑ x, w x = 0 := congrArg Prod.fst h0
    have hl : (fun p : Fin m ↦ ∑ x, w x * x p) = 0 := congrArg (Prod.fst ∘ Prod.snd) h0
    have hm_mat : (∑ x, w x • quadVec x) = 0 := congrArg (Prod.snd ∘ Prod.snd) h0
    rcases mem_reducedExponentsLE_iff.mp (by rwa [ZMod.card 2] at hi) with ⟨hlt, hsum⟩
    rw [← Nat.cast_sum] at hsum
    let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ i k = 1
    have hcard_eq : S.card = ∑ k : Fin m, i k := card_filter_eq_one_of_lt_two hlt
    rw [show monomialFun (ZMod 2) i = fun x ↦ ∏ k ∈ S, x k from
      funext (monomialFun_zmod_two_eq_prod_filter hlt)]
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with hs0 | hs1 | hs2
    · rw [Finset.card_eq_zero.mp hs0]; simpa [dotProduct] using hc
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs1
      simpa [dotProduct, hp, mul_comm] using congrFun hl p
    · obtain ⟨p, q, hpq, hpq_set⟩ := Finset.card_eq_two.mp hs2
      have hmpq : (∑ x : Fin m → ZMod 2, w x • quadVec x) p q = 0 := by rw [hm_mat]; rfl
      simpa [dotProduct, hpq_set, Finset.prod_pair hpq, quadVec, hpq,
        Matrix.sum_apply, mul_comm] using hmpq

/-- Binary indicator sum $\sum_{v \in L} \delta_v \in \mathbb{F}_2^{\mathbb{F}_2^m}$ of a list
`L : List (Fin m → ZMod 2)`. -/
@[expose]
def listIndicatorWord {m : ℕ} (L : List (Fin m → ZMod 2)) : (Fin m → ZMod 2) → ZMod 2 :=
  (L.map fun v ↦ (Pi.single v (1 : ZMod 2) : (Fin m → ZMod 2) → ZMod 2)).sum

private lemma quadSyndrome_listIndicatorWord {m : ℕ} (L : List (Fin m → ZMod 2)) :
    hammingNorm (listIndicatorWord L) ≤ L.length ∧
      reedMullerSubThreeSyndrome m (listIndicatorWord L) =
        ((L.length : ZMod 2), L.sum, (L.map quadVec).sum) := by
  induction L with
  | nil => exact ⟨by simp [listIndicatorWord], by simp [listIndicatorWord]; rfl⟩
  | cons v L ih =>
    rcases ih with ⟨hnorm, hsyn⟩
    have hcons : listIndicatorWord (v :: L) = Pi.single v 1 + listIndicatorWord L := rfl
    rw [hcons, LinearMap.map_add, quadSyndrome_single, hsyn]
    exact ⟨(hammingNorm_add_le _ _).trans
      ((add_le_add (hammingNorm_single_le_one' v 1) hnorm).trans (by simp; omega)),
      by simp [add_comm]⟩

/-- Constructive McLoughlin covering decoder for $\mathcal{R}_2(m - 3, m)$: maps any binary
word `y : (Fin m → ZMod 2) → ZMod 2` to a codeword of `reedMullerCode (ZMod 2) ((m : ℤ) - 3) m`
at Hamming distance at most `m + 2` from `y` (for all `m : ℕ`, in particular `3 ≤ m`). -/
@[expose]
def mcloughlinCoverReedMullerSubThree (m : ℕ)
    (y : (Fin m → ZMod 2) → ZMod 2) : (Fin m → ZMod 2) → ZMod 2 :=
  let s := reedMullerSubThreeSyndrome m y
  let L₀ := reedMullerSubThreeLinQuadList m s.2.1 s.2.2
  let L := if (L₀.length : ZMod 2) = s.1 then L₀ else (0 : Fin m → ZMod 2) :: L₀
  y - listIndicatorWord L

private lemma mcloughlinCoverReedMullerSubThree_spec (m : ℕ)
    (y : (Fin m → ZMod 2) → ZMod 2) :
    mcloughlinCoverReedMullerSubThree m y ∈ reedMullerCode (ZMod 2) ((m : ℤ) - 3) m ∧
      hammingDist y (mcloughlinCoverReedMullerSubThree m y) ≤ m + 2 := by
  dsimp [mcloughlinCoverReedMullerSubThree]
  obtain ⟨hlen₀, hsum₀, hquad₀⟩ := linQuadListFuel_spec m Finset.univ
    (reedMullerSubThreeSyndrome m y).2.1 (reedMullerSubThreeSyndrome m y).2.2 (by simp)
    (isAltZModTwo_quadSyndrome_snd y)
    (fun _ h ↦ absurd (Finset.mem_univ _) h) (fun _ _ h ↦ absurd (Finset.mem_univ _) h)
  rw [Finset.card_univ, Fintype.card_fin] at hlen₀
  set L₀ := reedMullerSubThreeLinQuadList m
    (reedMullerSubThreeSyndrome m y).2.1 (reedMullerSubThreeSyndrome m y).2.2
  set L := if (L₀.length : ZMod 2) = (reedMullerSubThreeSyndrome m y).1
    then L₀ else (0 : Fin m → ZMod 2) :: L₀
  have hlen : L.length ≤ m + 2 := by
    by_cases h : (L₀.length : ZMod 2) = (reedMullerSubThreeSyndrome m y).1 <;>
      simp [L, h] <;> omega
  have hconst : (L.length : ZMod 2) = (reedMullerSubThreeSyndrome m y).1 := by
    by_cases h : (L₀.length : ZMod 2) = (reedMullerSubThreeSyndrome m y).1
    · simp [L, h]
    · simp only [L, h, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      generalize (L₀.length : ZMod 2) = a at h ⊢
      generalize (reedMullerSubThreeSyndrome m y).1 = b at h ⊢
      revert a b h; decide
  have hsum : L.sum = (reedMullerSubThreeSyndrome m y).2.1 := by
    dsimp [L]; split_ifs <;> simp [hsum₀]
  have hquad : (L.map quadVec).sum = (reedMullerSubThreeSyndrome m y).2.2 := by
    dsimp [L]; split_ifs <;> simp [hquad₀, quadVec_zero]
  obtain ⟨he_norm, he_syn⟩ := quadSyndrome_listIndicatorWord L
  refine ⟨mem_reedMullerCode_zmod_two_sub_three_iff.mpr ?_, ?_⟩
  · rw [LinearMap.map_sub, he_syn, hconst, hsum, hquad, sub_self]
  · rw [hammingDist_eq_hammingNorm_sub, sub_sub_cancel]
    exact he_norm.trans hlen

/-- Codeword membership for `mcloughlinCoverReedMullerSubThree`. -/
theorem mcloughlinCoverReedMullerSubThree_mem (m : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    mcloughlinCoverReedMullerSubThree m y ∈ reedMullerCode (ZMod 2) ((m : ℤ) - 3) m :=
  (mcloughlinCoverReedMullerSubThree_spec m y).1

/-- Hamming distance bound `≤ m + 2` for `mcloughlinCoverReedMullerSubThree`. -/
theorem hammingDist_mcloughlinCoverReedMullerSubThree_le (m : ℕ)
    (y : (Fin m → ZMod 2) → ZMod 2) :
    hammingDist y (mcloughlinCoverReedMullerSubThree m y) ≤ m + 2 :=
  (mcloughlinCoverReedMullerSubThree_spec m y).2

/-- **McLoughlin's covering radius bound for $\mathcal{R}_2(m - 3, m)$**: for every
$m \in \mathbb{N}$ (in particular $3 \le m$),
`coveringRadius (reedMullerCode (ZMod 2) ((m : ℤ) - 3) m) ≤ m + 2`. -/
theorem coveringRadius_reedMullerCode_zmod_two_sub_three_le (m : ℕ) :
    coveringRadius
      (reedMullerCode (ZMod 2) ((m : ℤ) - 3) m : Set ((Fin m → ZMod 2) → ZMod 2)) ≤ m + 2 := by
  rw [coveringRadius_le_iff ⟨0, (reedMullerCode (ZMod 2) ((m : ℤ) - 3) m).zero_mem⟩]; intro y
  exact ⟨mcloughlinCoverReedMullerSubThree m y, mcloughlinCoverReedMullerSubThree_mem m y,
    mem_hammingBall.mpr ((hammingDist_comm _ _).trans_le
      (hammingDist_mcloughlinCoverReedMullerSubThree_le m y))⟩

/-- Natural-number degree form of McLoughlin's bound for `3 ≤ m`. -/
theorem coveringRadius_reedMullerCode_zmod_two_natSub_three_le {m : ℕ} (hm : 3 ≤ m) :
    coveringRadius
      (reedMullerCode (ZMod 2) ((m - 3 : ℕ) : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) ≤ m + 2 := by
  rw [Nat.cast_sub hm, Nat.cast_ofNat]; exact coveringRadius_reedMullerCode_zmod_two_sub_three_le m

private lemma mul_sum_range_pow_le (d m : ℕ) :
    ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range m, (k : ℝ) ^ d ≤ (m : ℝ) ^ (d + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : ((d + 1 : ℕ) : ℝ) * (m : ℝ) ^ d + (m : ℝ) ^ (d + 1) ≤
        ((m + 1 : ℕ) : ℝ) ^ (d + 1) := by
      rw [show (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 by push_cast; ring, add_pow (m : ℝ) 1 (d + 1),
        Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        mul_one, Finset.sum_range_succ]
      have hrest : (0 : ℝ) ≤ ∑ x ∈ Finset.range d,
          (m : ℝ) ^ x * (1 : ℝ) ^ (d + 1 - x) * ((d + 1).choose x : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hd_term : (m : ℝ) ^ d * (1 : ℝ) ^ (d + 1 - d) * ((d + 1).choose d : ℝ) =
          ((d + 1 : ℕ) : ℝ) * (m : ℝ) ^ d := by
        rw [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, mul_one, mul_comm]
      linarith
    linarith

private noncomputable def covRM (r : ℤ) (n : ℕ) : ℕ :=
  coveringRadius (reedMullerCode (ZMod 2) r n : Set ((Fin n → ZMod 2) → ZMod 2))

private lemma covRM_sub_succ_le_sum {s m : ℕ} (hsm : s + 1 ≤ m) :
    covRM ((m : ℤ) - ((s + 1 : ℕ) : ℤ)) m ≤
      covRM 0 (s + 1) + ∑ k ∈ Finset.Ico (s + 1) m, covRM ((k : ℤ) - (s : ℤ)) k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hsm
  induction t with
  | zero => rw [Nat.add_zero, sub_self, Finset.Ico_self, Finset.sum_empty, add_zero]
  | succ t ih =>
    let k := (s + 1) + t
    have hrec : covRM (((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) (k + 1) ≤
        covRM ((k : ℤ) - (s : ℤ)) k + covRM ((k : ℤ) - ((s + 1 : ℕ) : ℤ)) k := by
      have h := coveringRadius_reedMullerCode_zmod_two_succ_le
        (((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) k
      have hr1 : (((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) = (k : ℤ) - (s : ℤ) := by push_cast; ring
      have hr2 : (((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) - 1) =
          (k : ℤ) - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
      dsimp only [covRM]; rw [hr2] at h; rw [hr1] at h ⊢; exact h
    have ih' := ih (by omega)
    change covRM (((k + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ)) (k + 1) ≤
      covRM 0 (s + 1) + ∑ j ∈ Finset.Ico (s + 1) (k + 1), covRM ((j : ℤ) - (s : ℤ)) j
    rw [Finset.sum_Ico_succ_top (by omega : s + 1 ≤ k)]; dsimp only [k] at hrec ⊢; omega

/-- **Cohen–Litsyn polynomial covering radius bound**: for every integer $s \ge 3$, there exists a
nonnegative constant $C \ge 0$ such that for all $m \ge s$,
$R(\mathcal{R}_2(m - s, m)) \le \frac{m^{s - 2}}{(s - 2)!} + C \, m^{s - 3}$. -/
theorem exists_coveringRadius_reedMullerCode_zmod_two_sub_le {s : ℕ} (hs : 3 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, s ≤ m →
      (coveringRadius
        (reedMullerCode (ZMod 2) ((m : ℤ) - s) m : Set ((Fin m → ZMod 2) → ZMod 2)) : ℝ) ≤
        (m : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ) + C * (m : ℝ) ^ (s - 3) := by
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, s ≤ m → (covRM ((m : ℤ) - s) m : ℝ) ≤
    (m : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ) + C * (m : ℝ) ^ (s - 3)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction d with
  | zero =>
    refine ⟨2, by norm_num, fun m _ ↦ ?_⟩
    have hcast : (covRM ((m : ℤ) - ((0 + 3 : ℕ) : ℤ)) m : ℝ) ≤ (m : ℝ) + 2 := by
      exact_mod_cast coveringRadius_reedMullerCode_zmod_two_sub_three_le m
    norm_num [Nat.factorial] at hcast ⊢; linarith
  | succ d ih =>
    obtain ⟨Cs, hCs_nn, hCs⟩ := ih (by omega)
    refine ⟨(2 : ℝ) ^ (d + 3 + 1) + Cs, by positivity, fun m hm ↦ ?_⟩
    have htel := covRM_sub_succ_le_sum (s := d + 3) (m := m) (by omega)
    have hbase : covRM 0 (d + 3 + 1) ≤ 2 ^ (d + 3 + 1) :=
      (coveringRadius_le_card _).trans_eq (by simp [ZMod.card 2])
    have h1 : (covRM ((m : ℤ) - ((d + 1 + 3 : ℕ) : ℤ)) m : ℝ) ≤
        (2 : ℝ) ^ (d + 3 + 1) +
          ∑ k ∈ Finset.Ico (d + 3 + 1) m, (covRM ((k : ℤ) - ((d + 3 : ℕ) : ℤ)) k : ℝ) := by
      rw [show d + 1 + 3 = d + 3 + 1 by omega]
      exact_mod_cast htel.trans (Nat.add_le_add_right hbase _)
    have hsum_ih : ∑ k ∈ Finset.Ico (d + 3 + 1) m, (covRM ((k : ℤ) - ((d + 3 : ℕ) : ℤ)) k : ℝ) ≤
        ∑ k ∈ Finset.Ico (d + 3 + 1) m,
          ((k : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) + Cs * (k : ℝ) ^ d) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk_ge : d + 3 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        simpa [show d + 3 - 2 = d + 1 by omega, show d + 3 - 3 = d by omega] using hCs k hk_ge
    have hsub_range : Finset.Ico (d + 3 + 1) m ⊆ Finset.range m :=
      fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hsum1 : ∑ k ∈ Finset.Ico (d + 3 + 1) m, (k : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤
        (m : ℝ) ^ (d + 2) / ((d + 2).factorial : ℝ) := by
      have hico := Finset.sum_le_sum_of_subset_of_nonneg hsub_range
        (f := fun k : ℕ ↦ (k : ℝ) ^ (d + 1)) fun _ _ _ ↦ by positivity
      have hd2_pos : (0 : ℝ) < ((d + 1 + 1 : ℕ) : ℝ) := by positivity
      have hfac_nn : (0 : ℝ) ≤ ((d + 1).factorial : ℝ) := by positivity
      have hfac_eq : ((d + 2).factorial : ℝ) =
          ((d + 1 + 1 : ℕ) : ℝ) * ((d + 1).factorial : ℝ) := by
        rw [show d + 2 = (d + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [← Finset.sum_div, hfac_eq, ← div_div]
      exact div_le_div_of_nonneg_right
        (hico.trans ((le_div_iff₀ hd2_pos).mpr (by linarith [mul_sum_range_pow_le (d + 1) m])))
        hfac_nn
    have hsum2 : ∑ k ∈ Finset.Ico (d + 3 + 1) m, Cs * (k : ℝ) ^ d ≤
        Cs * (m : ℝ) ^ (d + 1) := by
      rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hCs_nn
      have hico := Finset.sum_le_sum_of_subset_of_nonneg hsub_range
        (f := fun k : ℕ ↦ (k : ℝ) ^ d) fun _ _ _ ↦ by positivity
      have h1' : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have hsum_nn : (0 : ℝ) ≤ ∑ k ∈ Finset.range m, (k : ℝ) ^ d :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith [mul_sum_range_pow_le d m]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (d + 1) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
    have hconst_le : (2 : ℝ) ^ (d + 3 + 1) ≤ (2 : ℝ) ^ (d + 3 + 1) * (m : ℝ) ^ (d + 1) := by
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (d + 3 + 1) by positivity]
    rw [Finset.sum_add_distrib] at hsum_ih
    simp only [show d + 1 + 3 - 2 = d + 2 by omega, show d + 1 + 3 - 3 = d + 1 by omega]
    linarith

/-- Concrete non-vacuity witness at `m = 3`:
* `reedMullerCode (ZMod 2) 1 3 = extendedBinaryHammingCode 3` with dimension `4`, minimum distance
  `4`, and covering radius `2`;
* `reedMullerCode (ZMod 2) 0 3 = repetitionCode (ZMod 2) (Fin 3 → ZMod 2)` with exact covering
  radius `4 ≤ 3 + 2` (verifying McLoughlin's bound at `m = 3, s = 3`). -/
theorem reedMullerCode_zmod_two_covering_witness_three :
    reedMullerCode (ZMod 2) 1 3 = extendedBinaryHammingCode 3 ∧
      Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 3) = 4 ∧
      (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 ∧
      coveringRadius (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)) = 2 ∧
      coveringRadius (reedMullerCode (ZMod 2) 0 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)) = 4 ∧
      coveringRadius (reedMullerCode (ZMod 2) ((3 : ℤ) - 3) 3 :
        Set ((Fin 3 → ZMod 2) → ZMod 2)) ≤ 3 + 2 := by
  have hrm1 : reedMullerCode (ZMod 2) 1 3 = extendedBinaryHammingCode 3 := by
    simpa using reedMullerCode_zmod_two_sub_two_eq_extendedBinaryHammingCode 3
  have hdim1 : Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 3) = 4 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, finrank_reedMullerCode_zmod_two]; decide
  have hdist1 : (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist =
      4 := by simpa using hammingMinDist_reedMullerCode_zmod_two (r := 1) (m := 3) (by omega)
  have hcov1 : coveringRadius (reedMullerCode (ZMod 2) 1 3 :
      Set ((Fin 3 → ZMod 2) → ZMod 2)) = 2 := by
    rw [hrm1]; exact coveringRadius_extendedBinaryHammingCode (by omega)
  have hcov0 : coveringRadius (reedMullerCode (ZMod 2) 0 3 :
      Set ((Fin 3 → ZMod 2) → ZMod 2)) = 4 := by
    rw [reedMullerCode_zero_eq_repetitionCode]
    let C := repetitionCode (ZMod 2) (Fin 3 → ZMod 2)
    have hC_ne : (C : Set ((Fin 3 → ZMod 2) → ZMod 2)).Nonempty := ⟨0, C.zero_mem⟩
    have h1_mem : Function.const (Fin 3 → ZMod 2) (1 : ZMod 2) ∈ C :=
      (mem_repetitionCode _ _).mpr ⟨1, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [coveringRadius_le_iff hC_ne]; intro y
      have hsum_wt : hammingDist (0 : (Fin 3 → ZMod 2) → ZMod 2) y +
          hammingDist (Function.const (Fin 3 → ZMod 2) (1 : ZMod 2)) y = 8 := by
        rw [hammingDist, hammingDist]
        have hnot : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
            Function.const (Fin 3 → ZMod 2) (1 : ZMod 2) x ≠ y x) =
            Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦
              ¬((0 : (Fin 3 → ZMod 2) → ZMod 2) x ≠ y x) := by
          ext x; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, Function.const_apply, Pi.zero_apply]
          generalize y x = a; revert a; decide
        rw [hnot, Finset.card_filter_add_card_filter_not]; decide
      by_cases hle4 : hammingDist (0 : (Fin 3 → ZMod 2) → ZMod 2) y ≤ 4
      · exact ⟨0, C.zero_mem, mem_hammingBall.mpr hle4⟩
      · exact ⟨Function.const _ 1, h1_mem, mem_hammingBall.mpr (by omega)⟩
    · let y₀ : (Fin 3 → ZMod 2) → ZMod 2 := fun x ↦ x 0
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y₀ hC_ne
      obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 3 → ZMod 2)).mp hc
      have h4 : 4 ≤ hammingDist y₀ (Function.const (Fin 3 → ZMod 2) a) := by
        clear hc hdist; revert a; decide
      exact (h4.trans_eq hdist).trans (hammingDistInf_le_coveringRadius hC_ne y₀)
  exact ⟨hrm1, hdim1, hdist1, hcov1, hcov0,
    coveringRadius_reedMullerCode_zmod_two_sub_three_le 3⟩

end McLoughlinAndCohenLitsyn

end CodingTheory
