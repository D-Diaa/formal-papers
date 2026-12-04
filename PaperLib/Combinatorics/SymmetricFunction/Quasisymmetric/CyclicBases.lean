module

public import PaperLib.Combinatorics.SymmetricFunction.Quasisymmetric.Cyclic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cyclic Bases of $\mathrm{cQSym}_n(R)$ and Cyclically Weakly Increasing Words

This module extends `PaperLib.Combinatorics.SymmetricFunction.Quasisymmetric.Cyclic` with:
- the cyclic-stabilizer multiplicity and divisibility formula $M^{\mathrm{cyc}}_\alpha = d \cdot
  \widetilde{M}^{\mathrm{cyc}}_{[\alpha]}$ with $d \mid n$;
- linear independence of $\{M^{\mathrm{cyc}}_{n, E}\}_{[E] \in c2_0^{[n]}}$ when positive divisors
  of $n$ are regular, and free $R$-module bases $\{M^{\mathrm{cyc}}_{n, E}\}$ and
  $\{F^{\mathrm{cyc}}_{n, E}\}$ when positive divisors of $n$ are units in $R$;
- the Adin--Gessel--Reiner--Roichman combinatorial presentation of $F^{\mathrm{cyc}}_{n, E}$ via
  cyclically weakly increasing pairs $P^{\mathrm{cyc}}_{n, E}$, its principal specialization
  formula, and concrete degree-$4$ verifications.

## Main declarations

- **Multiplicity & divisor-unit bases**:
  `PaperLib.Quasisymmetric.cyclicMonomialQSym_eq_stabilizer_smul`,
  `PaperLib.Quasisymmetric.linearIndependent_cyclicMonomialSubsetQSymHom`,
  `PaperLib.Quasisymmetric.cyclicMonomialSubsetBasis`, and
  `PaperLib.Quasisymmetric.cyclicFundamentalQSymBasis`.
- **Cyclically weakly increasing pairs**: `PaperLib.Quasisymmetric.IsCyclicWeaklyIncPair`,
  `PaperLib.Quasisymmetric.cyclicWeaklyIncPairFinset`,
  `PaperLib.Quasisymmetric.coeff_cyclicFundamentalQSym_eq_card_pairs`, and
  `PaperLib.Quasisymmetric.principalSpecialization_cyclicFundamentalQSym`.
- **Degree-4 checks**: `PaperLib.Quasisymmetric.cyclicMonomialQSym_four_table`,
  `PaperLib.Quasisymmetric.cyclicMonomialSubsetQSym_four_one_three`,
  `PaperLib.Quasisymmetric.cyclicFundamentalQSym_four_one_three`, and
  `PaperLib.Quasisymmetric.principalSpecialization_cyclicFundamentalQSym_four_one_three`.
-/

public section

noncomputable section

namespace PaperLib

namespace Quasisymmetric

open scoped PaperLib.Composition

/-! ### 1. Cyclic Monomial Multiplicity, Periodicity, and Divisor-Unit Bases -/

section StabilizerAndBases

private theorem stabilizer_pos_and_dvd {n : ℕ} (hn : 0 < n) (α : Composition n) :
    let d := ((Finset.range α.length).filter fun r ↦ Composition.rotate α r = α).card
    0 < d ∧ d ∣ n := by
  classical
  intro d
  set s := α.length
  set S := (Finset.range s).filter fun r ↦ Composition.rotate α r = α
  have hs : 0 < s := α.length_pos_of_pos hn
  have hS_pos : 0 < S.card := Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, Composition.rotate_zero α⟩⟩
  let S' := (Finset.Icc 1 s).filter fun r ↦ Composition.rotate α r = α
  have hS'_ne : S'.Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs, le_rfl⟩, Composition.rotate_length_self α⟩⟩
  let p := S'.min' hS'_ne
  have hp_mem := Finset.mem_filter.mp (S'.min'_mem hS'_ne)
  have hp_Icc := Finset.mem_Icc.mp hp_mem.1
  have hp_rot : Composition.rotate α p = α := hp_mem.2
  have hrot_mul : ∀ k : ℕ, Composition.rotate α (p * k) = α := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Composition.rotate_rotate, ih, hp_rot]
  have hrot_iff : ∀ r : ℕ, Composition.rotate α r = α ↔ p ∣ r := fun r ↦ by
    refine ⟨fun hr ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ hrot_mul k⟩
    have hmod_rot : Composition.rotate α (r % p) = α := by
      have hdiv : p * (r / p) + r % p = r := Nat.div_add_mod r p
      conv_rhs => rw [← hr, ← hdiv]
      rw [← Composition.rotate_rotate, hrot_mul]
    by_contra hnot
    have hpos : 0 < r % p := Nat.pos_of_ne_zero fun h0 ↦ hnot (Nat.dvd_of_mod_eq_zero h0)
    have hlt : r % p < p := Nat.mod_lt r hp_Icc.1
    have hmem : r % p ∈ S' := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le.trans hp_Icc.2⟩, hmod_rot⟩
    exact absurd (S'.min'_le _ hmem) (not_le_of_gt hlt)
  obtain ⟨q, hq⟩ : p ∣ s := (hrot_iff s).mp (Composition.rotate_length_self α)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq; omega
  have hS_card : S.card = q := by
    have himg : S = (Finset.range q).image (p * ·) := by
      ext r; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image, hrot_iff]
      constructor
      · rintro ⟨hr, ⟨k, rfl⟩⟩; refine ⟨k, ?_, rfl⟩
        rw [hq] at hr; exact (Nat.mul_lt_mul_left hp_Icc.1).mp hr
      · rintro ⟨k, hk, rfl⟩; refine ⟨?_, ⟨k, rfl⟩⟩
        rw [hq]; exact (Nat.mul_lt_mul_left hp_Icc.1).mpr hk
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp_Icc.1 h,
      Finset.card_range]
  have hlen : α.blocks.length = q * p := by
    rw [Composition.blocks_length, show α.length = p * q from hq, mul_comm]
  have hj_bound : ∀ j : Fin p, j.1 < α.blocks.length := fun j ↦ by
    rw [hlen]; exact lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left p hq_pos)
  have hlt_len_fn : ∀ (k : Fin q) (j : Fin p), k.1 * p + j.1 < α.blocks.length := fun k j ↦ by
    rw [hlen]
    calc
      k.1 * p + j.1 < k.1 * p + p := Nat.add_lt_add_left j.2 _
      _ = (k.1 + 1) * p := by ring
      _ ≤ q * p := Nat.mul_le_mul_right p k.isLt
  have hblock_period : ∀ (k : Fin q) (j : Fin p),
      α.blocks[k.1 * p + j.1]'(hlt_len_fn k j) = α.blocks[j.1]'(hj_bound j) := fun k j ↦ by
    have hlt_len : k.1 * p + j.1 < α.blocks.length := hlt_len_fn k j
    have hmod_eq : (j.1 + p * k.1) % α.blocks.length = k.1 * p + j.1 := by
      rw [mul_comm p k.1, add_comm j.1]; exact Nat.mod_eq_of_lt hlt_len
    have hrot_blk := congrArg (fun c : Composition n ↦ c.blocks[j.1]?) (hrot_mul k.1)
    rw [List.getElem?_eq_getElem (by simpa [Composition.rotate_blocks] using hj_bound j),
      List.getElem?_eq_getElem (hj_bound j), Option.some.injEq] at hrot_blk
    simp only [Composition.rotate_blocks, List.getElem_rotate, hmod_eq] at hrot_blk
    exact hrot_blk
  have hsum : n = q * ∑ j : Fin p, α.blocks[j.1]'(hj_bound j) := by
    have hsum0 : n = ∑ i : Fin (q * p), α.blocks[i.1]'(by rw [hlen]; exact i.isLt) := by
      conv_lhs => rw [← α.blocks_sum, ← List.ofFn_getElem (xs := α.blocks), List.sum_ofFn]
      exact (Equiv.sum_comp (finCongr hlen).symm
        fun i : Fin α.blocks.length ↦ α.blocks[i.1]'i.isLt).symm
    conv_lhs => rw [hsum0]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hprod_eq : (∑ k : Fin q, ∑ j : Fin p,
        α.blocks[(finProdFinEquiv (k, j)).1]'(by rw [hlen]; exact (finProdFinEquiv (k, j)).isLt)) =
        ∑ _ : Fin q, ∑ j : Fin p, α.blocks[j.1]'(hj_bound j) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : (finProdFinEquiv (k, j)).1 = k.1 * p + j.1 := by
        simp [finProdFinEquiv]; ring
      simpa only [hidx] using hblock_period k j
    rw [hprod_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ⟨hS_pos, show d ∣ n by rw [show d = S.card from rfl, hS_card]; exact ⟨_, hsum⟩⟩

private theorem stabilizer_card_rotate_eq_fiber {n : ℕ} (hn : 0 < n) (α β : Composition n)
    (hrel : Composition.IsCyclicShift α β) :
    ((Finset.range α.length).filter fun r ↦ Composition.rotate α r = β).card =
      ((Finset.range α.length).filter fun r ↦ Composition.rotate α r = α).card := by
  classical
  have hs : 0 < α.length := α.length_pos_of_pos hn
  rcases Composition.isCyclicShift_iff.mp hrel with ⟨k₀, rfl⟩
  set r₀ := k₀ % α.length
  have hr₀_lt : r₀ < α.length := Nat.mod_lt k₀ hs
  rw [← Composition.rotate_mod α k₀]
  refine Finset.card_nbij' (fun r ↦ (r + (α.length - r₀)) % α.length)
    (fun t ↦ (t + r₀) % α.length)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hs), by
      have hr' := Finset.mem_filter.mp hr
      rw [Composition.rotate_mod]
      have h := congrArg (fun c : Composition n ↦ Composition.rotate c (α.length - r₀)) hr'.2
      rw [Composition.rotate_rotate, Composition.rotate_rotate,
        show r₀ + (α.length - r₀) = α.length by omega, Composition.rotate_length_self] at h
      exact h⟩)
    (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hs), by
      have ht' := Finset.mem_filter.mp ht
      rw [Composition.rotate_mod, ← Composition.rotate_rotate, ht'.2]⟩)
    (fun r hr ↦ by
      dsimp only
      have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      rw [Nat.mod_add_mod, show r + (α.length - r₀) + r₀ = r + 1 * α.length by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt])
    (fun t ht ↦ by
      dsimp only
      have ht_lt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      rw [Nat.mod_add_mod, show t + r₀ + (α.length - r₀) = t + 1 * α.length by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht_lt])

/-- Multiplicity formula $M^{\mathrm{cyc}}_\alpha = d \cdot \widetilde{M}^{\mathrm{cyc}}_{[\alpha]}$
where $d = |\{0 \le r < \ell(\alpha) \mid \mathrm{rot}_r(\alpha) = \alpha\}|$ satisfies
$0 < d$ and $d \mid n$. -/
theorem cyclicMonomialQSym_eq_stabilizer_smul (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (α : Composition n) :
    let d := ((Finset.range α.length).filter fun r ↦ Composition.rotate α r = α).card
    0 < d ∧ d ∣ n ∧
      cyclicMonomialQSym R α = (d : R) • cyclicOrbitMonomialQSym R ⟦α⟧ := by
  classical
  intro d
  obtain ⟨hd_pos, hd_dvd⟩ := stabilizer_pos_and_dvd hn α
  refine ⟨hd_pos, hd_dvd, ?_⟩
  apply cQSym.ext_coeff; intro u
  simp only [SetLike.val_smul, map_smul, coeff_cyclicOrbitMonomialQSym]
  by_cases hdeg : u.degree = n
  · simp only [hdeg, ↓reduceDIte, coeff_cyclicMonomialQSym_pos R hn]
    let β : Composition n :=
      ⟨suppVals u, fun hk ↦ pos_of_mem_suppVals hk, (sum_suppVals u).trans hdeg⟩
    have hcongr : ∀ r ∈ Finset.range α.length,
        (if suppVals u = (Composition.rotate α r).blocks then (1 : R) else 0) =
          if Composition.rotate α r = β then 1 else 0 := fun r _ ↦ by
      simp only [show (suppVals u = (Composition.rotate α r).blocks) ↔
          (Composition.rotate α r = β) from
        ⟨fun h ↦ Composition.ext_iff.mpr h.symm, fun h ↦ h ▸ rfl⟩]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_boole]
    by_cases hrel : Composition.IsCyclicShift α β
    · have hq : (⟦β⟧ : CyclicComposition n) = ⟦α⟧ :=
        (Quotient.sound ((Composition.cyclicShiftSetoid_rel α β).mpr hrel)).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h, smul_eq_mul, mul_one,
        stabilizer_card_rotate_eq_fiber hn α β hrel]
    · have hq : (⟦β⟧ : CyclicComposition n) ≠ ⟦α⟧ := fun h ↦
        hrel ((Composition.cyclicShiftSetoid_rel α β).mp (Quotient.exact h.symm))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, smul_zero,
        Finset.card_filter_eq_zero_iff.mpr fun r _ hrot ↦
          hrel (Composition.isCyclicShift_iff.mpr ⟨r, hrot⟩),
        Nat.cast_zero]
  · simp only [hdeg, ↓reduceDIte, smul_zero]
    have hhom : MvPowerSeries.IsHomogeneous (cyclicMonomialQSym R α : MvPowerSeries ℕ+ R) n :=
      cQSymHomogeneous.isHomogeneous ⟨_, cyclicMonomialQSym_mem_homogeneous R α⟩
    exact MvPowerSeries.IsHomogeneous.coeff_eq_zero hhom (by simpa [Finsupp.degree] using hdeg)

/-- Homogeneous version of `Quasisymmetric.cyclicMonomialQSym_eq_stabilizer_smul` in
`cQSymHomogeneous R n`. -/
theorem cyclicMonomialQSymHom_eq_stabilizer_smul (R : Type*) [CommSemiring R] {n : ℕ}
    (hn : 0 < n) (α : Composition n) :
    let d := ((Finset.range α.length).filter fun r ↦ Composition.rotate α r = α).card
    0 < d ∧ d ∣ n ∧
      cyclicMonomialQSymHom R α = (d : R) • cyclicOrbitMonomialQSymHom R ⟦α⟧ := by
  obtain ⟨hd1, hd2, heq⟩ := cyclicMonomialQSym_eq_stabilizer_smul R hn α
  exact ⟨hd1, hd2, cQSymHomogeneous.toCQSym_injective n (by simpa using heq)⟩

/-- For `0 < n`, if every positive divisor `d ∣ n` is regular for scalar multiplication on `R`
(in particular whenever `R` is a domain of characteristic `0`), then `{M^{cyc}_{n, E}}` along any
cyclic-class representative selector is `R`-linearly independent in `cQSymHomogeneous R n`. -/
theorem linearIndependent_cyclicMonomialSubsetQSymHom (R : Type*) [CommSemiring R]
    {n : ℕ} (hn : 0 < n)
    (hreg : ∀ d : ℕ, 0 < d → d ∣ n → IsSMulRegular R (d : R))
    (sel : CyclicNonemptySubset n → NonemptySubsetIcc n)
    (hsel : ∀ C : CyclicNonemptySubset n, (⟦sel C⟧ : CyclicNonemptySubset n) = C) :
    LinearIndependent R fun C : CyclicNonemptySubset n ↦
      cyclicMonomialSubsetQSymHom R n (sel C).1 := by
  classical
  let α : CyclicNonemptySubset n → Composition n := fun D ↦ nonemptySubsetToComp (sel D)
  let d : CyclicNonemptySubset n → ℕ := fun D ↦
    ((Finset.range (α D).length).filter fun r ↦ Composition.rotate (α D) r = α D).card
  let b₀ := cyclicOrbitMonomialBasis R n
  have hterm : ∀ D : CyclicNonemptySubset n,
      cyclicMonomialSubsetQSymHom R n (sel D).1 =
        (d D : R) • b₀ (cyclicSubsetCompEquiv hn D) := fun D ↦ by
    have heq := (cyclicMonomialQSymHom_eq_stabilizer_smul R hn (α D)).2.2
    have hsub : cyclicMonomialSubsetQSymHom R n (sel D).1 = cyclicMonomialQSymHom R (α D) := by
      apply cQSymHomogeneous.toCQSym_injective n
      rw [toCQSym_cyclicMonomialSubsetQSymHom, toCQSym_cyclicMonomialQSymHom]
      exact cyclicMonomialSubsetQSym_pos R hn (sel D).2.1 (sel D).2.2
    have hquot : (⟦α D⟧ : CyclicComposition n) = cyclicSubsetCompEquiv hn D := by
      conv_rhs => rw [← hsel D, cyclicSubsetCompEquiv_mk]
    rw [hsub, heq, hquot, cyclicOrbitMonomialBasis_apply]
  intro c₁ c₂ hsum
  ext C
  have hrepr := congrArg (fun f : cQSymHomogeneous R n ↦ b₀.repr f (cyclicSubsetCompEquiv hn C))
    hsum
  have hcalc : ∀ c : CyclicNonemptySubset n →₀ R,
      b₀.repr (Finsupp.linearCombination R
        (fun D ↦ cyclicMonomialSubsetQSymHom R n (sel D).1) c) (cyclicSubsetCompEquiv hn C) =
        (d C : R) * c C := fun c ↦ by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, hterm, smul_smul, map_sum, map_smul,
      Module.Basis.repr_self, Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single C]
    · simp [mul_comm]
    · intro D _ hDC
      have hne : cyclicSubsetCompEquiv hn D ≠ cyclicSubsetCompEquiv hn C :=
        (cyclicSubsetCompEquiv hn).injective.ne hDC
      simp [hne]
    · intro hnot
      simp [Finsupp.notMem_support_iff.mp hnot]
  rw [hcalc c₁, hcalc c₂] at hrepr
  have hd_spec := stabilizer_pos_and_dvd hn (α C)
  exact hreg (d C) hd_spec.1 hd_spec.2 hrepr

/-- When every positive divisor `d ∣ n` is a unit in the commutative semiring `R` (e.g. any
`ℚ`-algebra), `{M^{cyc}_{n, E}}_{[E] ∈ c2_0^{[n]}}` along any representative selector is a free
`R`-module basis of `cQSymHomogeneous R n`. -/
def cyclicMonomialSubsetBasis (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (hunit : ∀ d : ℕ, 0 < d → d ∣ n → IsUnit (d : R))
    (sel : CyclicNonemptySubset n → NonemptySubsetIcc n)
    (hsel : ∀ C : CyclicNonemptySubset n, (⟦sel C⟧ : CyclicNonemptySubset n) = C) :
    Module.Basis (CyclicNonemptySubset n) R (cQSymHomogeneous R n) :=
  Module.Basis.mk
    (linearIndependent_cyclicMonomialSubsetQSymHom R hn
      (fun d hd0 hd ↦ by
        rcases hunit d hd0 hd with ⟨u, hu⟩
        intro a b hab
        simpa [← hu] using congrArg ((u⁻¹ : Rˣ) • ·) hab)
      sel hsel)
    (by
      intro f _
      let α : CyclicNonemptySubset n → Composition n := fun D ↦ nonemptySubsetToComp (sel D)
      let d : CyclicNonemptySubset n → ℕ := fun D ↦
        ((Finset.range (α D).length).filter fun r ↦ Composition.rotate (α D) r = α D).card
      let b₀ := cyclicOrbitMonomialBasis R n
      have hterm : ∀ D : CyclicNonemptySubset n,
          b₀ (cyclicSubsetCompEquiv hn D) ∈
            Submodule.span R (Set.range fun C ↦ cyclicMonomialSubsetQSymHom R n (sel C).1) :=
        fun D ↦ by
          have heq := (cyclicMonomialQSymHom_eq_stabilizer_smul R hn (α D)).2.2
          have hsub :
              cyclicMonomialSubsetQSymHom R n (sel D).1 = cyclicMonomialQSymHom R (α D) := by
            apply cQSymHomogeneous.toCQSym_injective n
            rw [toCQSym_cyclicMonomialSubsetQSymHom, toCQSym_cyclicMonomialQSymHom]
            exact cyclicMonomialSubsetQSym_pos R hn (sel D).2.1 (sel D).2.2
          have hquot : (⟦α D⟧ : CyclicComposition n) = cyclicSubsetCompEquiv hn D := by
            conv_rhs => rw [← hsel D, cyclicSubsetCompEquiv_mk]
          have hd_spec := stabilizer_pos_and_dvd hn (α D)
          obtain ⟨u, hu⟩ := hunit (d D) hd_spec.1 hd_spec.2
          have hmem : cyclicMonomialSubsetQSymHom R n (sel D).1 ∈
              Submodule.span R (Set.range fun C ↦ cyclicMonomialSubsetQSymHom R n (sel C).1) :=
            Submodule.subset_span ⟨D, rfl⟩
          have hb_eq : b₀ (cyclicSubsetCompEquiv hn D) =
              (u⁻¹ : Rˣ) • cyclicMonomialSubsetQSymHom R n (sel D).1 := by
            rw [hsub, heq, hquot, cyclicOrbitMonomialBasis_apply, ← hu, Units.smul_def, smul_smul]
            simp
          rw [hb_eq, Units.smul_def]
          exact Submodule.smul_mem _ _ hmem
      have hf_eq : f = ∑ C : CyclicNonemptySubset n,
          (b₀.repr f (cyclicSubsetCompEquiv hn C)) • b₀ (cyclicSubsetCompEquiv hn C) := by
        calc
          f = ∑ C' : CyclicComposition n, b₀.repr f C' • b₀ C' := (b₀.sum_repr f).symm
          _ = _ := (Equiv.sum_comp (cyclicSubsetCompEquiv hn)
            fun C' ↦ b₀.repr f C' • b₀ C').symm
      rw [hf_eq]
      exact Submodule.sum_mem _ fun C _ ↦ Submodule.smul_mem _ _ (hterm C))

@[simp]
theorem cyclicMonomialSubsetBasis_apply (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (hunit : ∀ d : ℕ, 0 < d → d ∣ n → IsUnit (d : R))
    (sel : CyclicNonemptySubset n → NonemptySubsetIcc n)
    (hsel : ∀ C : CyclicNonemptySubset n, (⟦sel C⟧ : CyclicNonemptySubset n) = C)
    (C : CyclicNonemptySubset n) :
    cyclicMonomialSubsetBasis R hn hunit sel hsel C =
      cyclicMonomialSubsetQSymHom R n (sel C).1 :=
  Module.Basis.mk_apply _ _ C

private def cyclicFundamentalTransition (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n)
    (hunit : ∀ d : ℕ, 0 < d → d ∣ n → IsUnit (d : R))
    (sel : CyclicNonemptySubset n → NonemptySubsetIcc n)
    (hsel : ∀ C : CyclicNonemptySubset n, (⟦sel C⟧ : CyclicNonemptySubset n) = C) :
    cQSymHomogeneous R n ≃ₗ[R] cQSymHomogeneous R n :=
  let b := cyclicMonomialSubsetBasis R hn hunit sel hsel
  let Φ : cQSymHomogeneous R n →ₗ[R] cQSymHomogeneous R n :=
    b.constr R fun C ↦ cyclicFundamentalQSymHom R n (sel C).1
  let Ψ : cQSymHomogeneous R n →ₗ[R] cQSymHomogeneous R n :=
    b.constr R fun C ↦
      ∑ L ∈ (Finset.Icc 1 n).powerset with (sel C).1 ⊆ L,
        ((-1 : ℤ) ^ (L \ (sel C).1).card) • cyclicMonomialSubsetQSymHom R n L
  have hΦ_m : ∀ L ∈ (Finset.Icc 1 n).powerset, L.Nonempty →
      Φ (cyclicMonomialSubsetQSymHom R n L) = cyclicFundamentalQSymHom R n L := fun L hL hne ↦ by
    have hLsub : L ⊆ Finset.Icc 1 n := Finset.mem_powerset.mp hL
    let C : CyclicNonemptySubset n := ⟦⟨L, hLsub, hne⟩⟧
    obtain ⟨i, hi⟩ := (isCyclicShiftSubset_def _ _).mp
      ((cyclicShiftSubsetSetoid_rel (⟨L, hLsub, hne⟩ : NonemptySubsetIcc n) (sel C)).mp
        (Quotient.exact (hsel C).symm))
    have hL_eq : cyclicMonomialSubsetQSymHom R n L = b C := by
      rw [cyclicMonomialSubsetBasis_apply, ← hi,
        cyclicMonomialSubsetQSymHom_cyclicShiftIcc R i hLsub]
    have hF_eq : cyclicFundamentalQSymHom R n L = cyclicFundamentalQSymHom R n (sel C).1 := by
      rw [← hi, cyclicFundamentalQSymHom_cyclicShiftIcc R i hLsub]
    rw [hL_eq, hF_eq]; exact b.constr_basis R _ C
  have hΦΨ : Φ.comp Ψ = LinearMap.id := b.ext fun C ↦ by
    apply cQSymHomogeneous.toCQSym_injective n
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ, Module.Basis.constr_basis, map_sum,
      map_zsmul]
    have hterm : ∀ L ∈ (Finset.Icc 1 n).powerset.filter ((sel C).1 ⊆ ·),
        ((-1 : ℤ) ^ (L \ (sel C).1).card) •
            cQSymHomogeneous.toCQSym R n (Φ (cyclicMonomialSubsetQSymHom R n L)) =
          ((-1 : ℤ) ^ (L \ (sel C).1).card) • cyclicFundamentalQSym R n L := fun L hL ↦ by
      have hL' := Finset.mem_filter.mp hL
      have hne : L.Nonempty := (sel C).2.2.mono hL'.2
      rw [hΦ_m L hL'.1 hne, toCQSym_cyclicFundamentalQSymHom]
    rw [Finset.sum_congr rfl hterm, cyclicMonomialSubsetBasis_apply,
      toCQSym_cyclicMonomialSubsetQSymHom]
    exact (cyclicMonomialSubsetQSym_eq_sum_cyclicFundamentalQSym R n (sel C).2.1).symm
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    let A := LinearMap.toMatrix b b Ψ
    let B := LinearMap.toMatrix b b Φ
    have hBA : B * A = 1 := by
      rw [← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, hΦΨ, LinearMap.toMatrix_id]
    have hdet : IsUnit A.det := Matrix.isUnit_det_of_left_inverse hBA
    have hAB : A * B = 1 := by
      calc A * B = A * B * 1 := (Matrix.mul_one _).symm
        _ = A * B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hdet]
        _ = A * (B * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = A * A⁻¹ := by rw [hBA, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv A hdet
    have hmat : LinearMap.toMatrix b b (Ψ.comp Φ) = LinearMap.toMatrix b b LinearMap.id := by
      rw [← Module.End.mul_eq_comp, LinearMap.toMatrix_mul, hAB, LinearMap.toMatrix_id]
    exact (LinearMap.toMatrix b b).injective hmat
  LinearEquiv.ofLinearMap Φ Ψ hΦΨ hΨΦ

/-- When `R` is a commutative ring in which every positive divisor `d ∣ n` is a unit (e.g. any
`ℚ`-algebra), `{F^{cyc}_{n, E}}_{[E] ∈ c2_0^{[n]}}` along any representative selector is a free
`R`-module basis of `cQSymHomogeneous R n`. -/
def cyclicFundamentalQSymBasis (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n)
    (hunit : ∀ d : ℕ, 0 < d → d ∣ n → IsUnit (d : R))
    (sel : CyclicNonemptySubset n → NonemptySubsetIcc n)
    (hsel : ∀ C : CyclicNonemptySubset n, (⟦sel C⟧ : CyclicNonemptySubset n) = C) :
    Module.Basis (CyclicNonemptySubset n) R (cQSymHomogeneous R n) :=
  (cyclicMonomialSubsetBasis R hn hunit sel hsel).map
    (cyclicFundamentalTransition R hn hunit sel hsel)

@[simp]
theorem cyclicFundamentalQSymBasis_apply (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n)
    (hunit : ∀ d : ℕ, 0 < d → d ∣ n → IsUnit (d : R))
    (sel : CyclicNonemptySubset n → NonemptySubsetIcc n)
    (hsel : ∀ C : CyclicNonemptySubset n, (⟦sel C⟧ : CyclicNonemptySubset n) = C)
    (C : CyclicNonemptySubset n) :
    cyclicFundamentalQSymBasis R hn hunit sel hsel C =
      cyclicFundamentalQSymHom R n (sel C).1 := by
  rw [cyclicFundamentalQSymBasis, Module.Basis.map_apply]
  exact (cyclicMonomialSubsetBasis R hn hunit sel hsel).constr_basis R _ C

end StabilizerAndBases

/-! ### 2. Cyclically Weakly Increasing Pairs $P^{\mathrm{cyc}}_{n, E}$ & Specialization -/

section CyclicWeaklyIncPairs

/-- A pair `(w, k)` of a word `w : Fin n → ℕ+` and starting index `k ∈ [n]` belongs to
$P^{\mathrm{cyc}}_{n, E}$ if `w` is cyclically weakly increasing from position `k` and
`w_j < w_{\tau_{n, 1}(j)}` for every `j ∈ (E ∩ [n]) \ {\tau_{n, -1}(k)}`. -/
def IsCyclicWeaklyIncPair (n : ℕ) (E : Finset ℕ) (w : Fin n → ℕ+) (k : ℕ) : Prop :=
  ∃ hn : 0 < n, k ∈ Finset.Icc 1 n ∧
    (Monotone fun m : Fin n ↦
      w ⟨Nat.cyclicShiftMod n ((k : ℤ) - 1) (m.1 + 1) - 1, by
        have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn ((k : ℤ) - 1) (m.1 + 1))
        omega⟩) ∧
    (∀ j (hj : j ∈ E ∩ Finset.Icc 1 n), j ≠ Nat.cyclicShiftMod n (-1) k →
      w ⟨j - 1, by
        have := Finset.mem_Icc.mp (Finset.mem_inter.mp hj).2
        omega⟩ <
      w ⟨Nat.cyclicShiftMod n 1 j - 1, by
        have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn 1 j)
        omega⟩)

/-- Definitional characterization of `Quasisymmetric.IsCyclicWeaklyIncPair`. -/
theorem isCyclicWeaklyIncPair_iff (n : ℕ) (E : Finset ℕ) (w : Fin n → ℕ+) (k : ℕ) :
    IsCyclicWeaklyIncPair n E w k ↔
      ∃ hn : 0 < n, k ∈ Finset.Icc 1 n ∧
        (Monotone fun m : Fin n ↦
          w ⟨Nat.cyclicShiftMod n ((k : ℤ) - 1) (m.1 + 1) - 1, by
            have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn ((k : ℤ) - 1) (m.1 + 1))
            omega⟩) ∧
        (∀ j (hj : j ∈ E ∩ Finset.Icc 1 n), j ≠ Nat.cyclicShiftMod n (-1) k →
          w ⟨j - 1, by
            have := Finset.mem_Icc.mp (Finset.mem_inter.mp hj).2
            omega⟩ <
          w ⟨Nat.cyclicShiftMod n 1 j - 1, by
            have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn 1 j)
            omega⟩) :=
  Iff.rfl

/-- Restricting `E` to `[1, n]` does not change `Quasisymmetric.IsCyclicWeaklyIncPair`. -/
@[simp]
theorem isCyclicWeaklyIncPair_inter_Icc (n : ℕ) (E : Finset ℕ) (w : Fin n → ℕ+) (k : ℕ) :
    IsCyclicWeaklyIncPair n (E ∩ Finset.Icc 1 n) w k ↔ IsCyclicWeaklyIncPair n E w k := by
  simp only [IsCyclicWeaklyIncPair, Finset.inter_assoc, Finset.inter_self]

/-- Decidability of `Quasisymmetric.IsCyclicWeaklyIncPair`. -/
instance instDecidablePredIsCyclicWeaklyIncPair (n : ℕ) (E : Finset ℕ) :
    DecidablePred fun p : (Fin n → ℕ+) × ℕ ↦ IsCyclicWeaklyIncPair n E p.1 p.2 := fun p ↦ by
  by_cases hn : 0 < n
  · refine decidable_of_iff (p.2 ∈ Finset.Icc 1 n ∧
        (∀ a b : Fin n, a ≤ b →
          p.1 ⟨Nat.cyclicShiftMod n ((p.2 : ℤ) - 1) (a.1 + 1) - 1, by
            have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn ((p.2 : ℤ) - 1) (a.1 + 1))
            omega⟩ ≤
          p.1 ⟨Nat.cyclicShiftMod n ((p.2 : ℤ) - 1) (b.1 + 1) - 1, by
            have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn ((p.2 : ℤ) - 1) (b.1 + 1))
            omega⟩) ∧
        (∀ j ∈ E ∩ Finset.Icc 1 n, j ≠ Nat.cyclicShiftMod n (-1) p.2 →
          ∀ hj : j ∈ Finset.Icc 1 n,
            p.1 ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩ <
            p.1 ⟨Nat.cyclicShiftMod n 1 j - 1, by
              have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn 1 j); omega⟩)) ?_
    dsimp only; rw [isCyclicWeaklyIncPair_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hn, h1, fun a b hab ↦ h2 a b hab,
      fun j hj hne ↦ h3 j hj hne (Finset.mem_inter.mp hj).2⟩,
      fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, fun a b hab ↦ h2 hab,
        fun j hj hne _ ↦ h3 j hj hne⟩⟩
  · exact isFalse fun h ↦ by
      dsimp only at h
      rw [isCyclicWeaklyIncPair_iff] at h
      rcases h with ⟨hn0, _⟩
      exact hn hn0

/-- Finite truncation of $P^{\mathrm{cyc}}_{n, E}$ to words with letters in `[1, m]`. -/
def cyclicWeaklyIncPairFinset (n m : ℕ) (E : Finset ℕ) : Finset ((Fin n → ℕ+) × ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦ pnatIcc m) ×ˢ Finset.Icc 1 n).filter
    fun p ↦ IsCyclicWeaklyIncPair n E p.1 p.2

@[simp]
theorem mem_cyclicWeaklyIncPairFinset {n m : ℕ} {E : Finset ℕ} {p : (Fin n → ℕ+) × ℕ} :
    p ∈ cyclicWeaklyIncPairFinset n m E ↔
      (∀ r : Fin n, (p.1 r : ℕ) ≤ m) ∧ IsCyclicWeaklyIncPair n E p.1 p.2 := by
  simp only [cyclicWeaklyIncPairFinset, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    mem_pnatIcc]
  constructor
  · rintro ⟨⟨hm, _⟩, hp⟩; exact ⟨hm, hp⟩
  · rintro ⟨hm, hp⟩; exact ⟨⟨hm, hp.choose_spec.1⟩, hp⟩

private theorem cyclicShiftMod_succ {n : ℕ} (hn : 0 < n) (a : ℤ) (e : ℕ) :
    Nat.cyclicShiftMod n a (e + 1) = Nat.cyclicShiftMod n (a + 1) e := by
  rw [Nat.cyclicShiftMod_def, Nat.cyclicShiftMod_def, ite_eq_right hn.ne',
    ite_eq_right hn.ne']
  congr 3
  push_cast
  ring

private def pairFiberEquivAscent {n : ℕ} (hn : 0 < n) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) (u : ℕ+ →₀ ℕ) (i : Finset.Icc 1 n) :
    {w : Fin n → ℕ+ //
        IsCyclicWeaklyIncPair n E w (Nat.cyclicShiftMod n 1 i.1) ∧
          (∑ r : Fin n, Finsupp.single (w r) 1) = u} ≃
      {v : Fin n → ℕ+ // Monotone v ∧
        (∀ m ∈ Finset.cyclicShiftIcc n (-(i.1 : ℤ)) E ∩ Finset.Icc 1 (n - 1),
          ∀ hm : m < n,
            v ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ < v ⟨m, hm⟩) ∧
        (∑ m : Fin n, Finsupp.single (v m) 1) = u} := by
  have hk_Icc : Nat.cyclicShiftMod n 1 i.1 ∈ Finset.Icc 1 n :=
    Nat.cyclicShiftMod_mem_Icc hn 1 i.1
  have hki_mod : ∀ x : ℕ,
      Nat.cyclicShiftMod n ((Nat.cyclicShiftMod n 1 i.1 : ℤ) - 1) x =
        Nat.cyclicShiftMod n (i.1 : ℤ) x := fun x ↦ by
    rw [← Nat.cyclicShiftMod_emod n _ x, ← Nat.cyclicShiftMod_emod n (i.1 : ℤ) x,
      Nat.coe_cyclicShiftMod_sub_one hn 1 i.1,
      show (1 : ℤ) + (i.1 : ℤ) - 1 = (i.1 : ℤ) by ring, Int.emod_emod]
  have hneg_k : Nat.cyclicShiftMod n (-1) (Nat.cyclicShiftMod n 1 i.1) = i.1 := by
    rw [Nat.cyclicShiftMod_add, show (-1 : ℤ) + 1 = 0 by ring, Nat.cyclicShiftMod_zero i.2]
  have hin : Nat.cyclicShiftMod n (i.1 : ℤ) n = i.1 := by
    conv_lhs => arg 3; rw [← Nat.cyclicShiftMod_neg_self hn i.1]
    exact Nat.cyclicShiftMod_neg_cancel_right (i.1 : ℤ) i.2
  let σ : Fin n ≃ Fin n :=
    { toFun := fun m ↦ ⟨Nat.cyclicShiftMod n (i.1 : ℤ) (m.1 + 1) - 1, by
        have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn (i.1 : ℤ) (m.1 + 1))
        omega⟩
      invFun := fun r ↦ ⟨Nat.cyclicShiftMod n (-(i.1 : ℤ)) (r.1 + 1) - 1, by
        have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn (-(i.1 : ℤ)) (r.1 + 1))
        omega⟩
      left_inv := fun m ↦ Fin.ext (by
        have h1 := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn (i.1 : ℤ) (m.1 + 1))
        dsimp only
        rw [Nat.sub_add_cancel h1.1, Nat.cyclicShiftMod_add, neg_add_cancel,
          Nat.cyclicShiftMod_zero (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        omega)
      right_inv := fun r ↦ Fin.ext (by
        have h1 := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn (-(i.1 : ℤ)) (r.1 + 1))
        dsimp only
        rw [Nat.sub_add_cancel h1.1, Nat.cyclicShiftMod_add, add_neg_cancel,
          Nat.cyclicShiftMod_zero (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        omega) }
  refine
    { toFun := fun ⟨w, hw, hsum⟩ ↦ ⟨w ∘ σ, ?_, ?_, ?_⟩
      invFun := fun ⟨v, hv_mono, hv_asc, hv_sum⟩ ↦ ⟨v ∘ σ.symm, ?_, ?_⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun r ↦ by simp [Function.comp])
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun m ↦ by simp [Function.comp]) }
  · obtain ⟨_, _, hmono, _⟩ := hw
    intro a b hab
    have ha := hmono hab
    simpa [σ, hki_mod] using ha
  · intro m hm hm_lt
    obtain ⟨_, _, _, hstrict⟩ := hw
    rcases Finset.mem_inter.mp hm with ⟨hm_sh, hm_Icc⟩
    have hm_Icc' := Finset.mem_Icc.mp hm_Icc
    have hm_Icc1n : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm_Icc'.1, by omega⟩
    let j := Nat.cyclicShiftMod n (i.1 : ℤ) m
    have hjE : j ∈ E := by
      simpa [j] using (Finset.mem_cyclicShiftIcc_iff hE hm_Icc1n).mp hm_sh
    have hj_inter : j ∈ E ∩ Finset.Icc 1 n := Finset.mem_inter.mpr ⟨hjE, hE hjE⟩
    have hj_Icc := Finset.mem_Icc.mp (hE hjE)
    have hj_ne : j ≠ Nat.cyclicShiftMod n (-1) (Nat.cyclicShiftMod n 1 i.1) := by
      rw [hneg_k]; intro hjeq
      have hback := congrArg (Nat.cyclicShiftMod n (-(i.1 : ℤ))) hjeq
      rw [Nat.cyclicShiftMod_neg_cancel_left (i.1 : ℤ) hm_Icc1n,
        Nat.cyclicShiftMod_neg_self hn i.1] at hback
      omega
    have hs1 : σ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm_lt⟩ = ⟨j - 1, by omega⟩ :=
      Fin.ext (by
        simp only [σ, Equiv.coe_fn_mk, j]
        rw [Nat.sub_add_cancel hm_Icc'.1])
    have hs2 : σ ⟨m, hm_lt⟩ = ⟨Nat.cyclicShiftMod n 1 j - 1, by
        have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn 1 j); omega⟩ :=
      Fin.ext (by
        simp only [σ, Equiv.coe_fn_mk, j]
        rw [cyclicShiftMod_succ hn (i.1 : ℤ) m, add_comm (i.1 : ℤ) 1,
          ← Nat.cyclicShiftMod_add])
    change w (σ ⟨m - 1, _⟩) < w (σ ⟨m, hm_lt⟩)
    rw [hs1, hs2]
    exact hstrict j hj_inter hj_ne
  · exact (Equiv.sum_comp σ fun r ↦ Finsupp.single (w r) 1).trans hsum
  · refine ⟨hn, hk_Icc, ?_, ?_⟩
    · intro a b hab
      have h := hv_mono hab
      have hidx : ∀ c : Fin n, σ.symm ⟨Nat.cyclicShiftMod n ((Nat.cyclicShiftMod n 1 i.1 : ℤ) - 1)
          (c.1 + 1) - 1, by
            have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn
              ((Nat.cyclicShiftMod n 1 i.1 : ℤ) - 1) (c.1 + 1))
            omega⟩ = c :=
        fun c ↦ (Equiv.symm_apply_eq σ).mpr (Fin.ext (by
          simp only [σ, Equiv.coe_fn_mk, hki_mod]))
      change v (σ.symm _) ≤ v (σ.symm _)
      rw [hidx a, hidx b]
      exact h
    · intro j hj hj_ne
      have hjE : j ∈ E := (Finset.mem_inter.mp hj).1
      have hj_Icc := Finset.mem_Icc.mp (Finset.mem_inter.mp hj).2
      let m := Nat.cyclicShiftMod n (-(i.1 : ℤ)) j
      have hm_Icc1n := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn (-(i.1 : ℤ)) j)
      have hm_ne : m ≠ n := fun hmn ↦ by
        apply hj_ne
        rw [hneg_k]
        have hfwd := congrArg (Nat.cyclicShiftMod n (i.1 : ℤ)) hmn
        dsimp only [m] at hfwd
        rwa [Nat.cyclicShiftMod_neg_cancel_right (i.1 : ℤ) (Finset.mem_inter.mp hj).2,
          hin] at hfwd
      have hm_lt : m < n := lt_of_le_of_ne hm_Icc1n.2 hm_ne
      have hm_sh : m ∈ Finset.cyclicShiftIcc n (-(i.1 : ℤ)) E := by
        rw [Finset.cyclicShiftIcc_def]
        exact Finset.mem_image_of_mem _ hjE
      have hm_mem : m ∈ Finset.cyclicShiftIcc n (-(i.1 : ℤ)) E ∩ Finset.Icc 1 (n - 1) :=
        Finset.mem_inter.mpr ⟨hm_sh, Finset.mem_Icc.mpr ⟨hm_Icc1n.1, by omega⟩⟩
      have hs1 : σ.symm ⟨j - 1, by omega⟩ =
          ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm_lt⟩ :=
        Fin.ext (by
          simp only [σ, Equiv.coe_fn_symm_mk, m]
          rw [Nat.sub_add_cancel hj_Icc.1])
      have hs2 : σ.symm ⟨Nat.cyclicShiftMod n 1 j - 1, by
          have := Finset.mem_Icc.mp (Nat.cyclicShiftMod_mem_Icc hn 1 j); omega⟩ = ⟨m, hm_lt⟩ :=
        (Equiv.symm_apply_eq σ).mpr (Fin.ext (by
          simp only [σ, Equiv.coe_fn_mk, m]
          rw [cyclicShiftMod_succ hn (i.1 : ℤ) (Nat.cyclicShiftMod n (-(i.1 : ℤ)) j),
            add_comm (i.1 : ℤ) 1, ← Nat.cyclicShiftMod_add,
            Nat.cyclicShiftMod_neg_cancel_right (i.1 : ℤ) (Finset.mem_inter.mp hj).2]))
      change v (σ.symm _) < v (σ.symm _)
      rw [hs1, hs2]
      exact hv_asc m hm_mem hm_lt
  · exact (Equiv.sum_comp σ.symm fun m ↦ Finsupp.single (v m) 1).trans hv_sum

private theorem finite_ascentTuple_fiber (n : ℕ) (E : Finset ℕ) (u : ℕ+ →₀ ℕ) :
    Finite {v : Fin n → ℕ+ // Monotone v ∧
      (∀ m ∈ E ∩ Finset.Icc 1 (n - 1), ∀ hm : m < n,
        v ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ < v ⟨m, hm⟩) ∧
      (∑ m : Fin n, Finsupp.single (v m) 1) = u} := by
  let B := u.support.sup PNat.val
  let emb :
      {v : Fin n → ℕ+ // Monotone v ∧
        (∀ m ∈ E ∩ Finset.Icc 1 (n - 1), ∀ hm : m < n,
          v ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ < v ⟨m, hm⟩) ∧
        (∑ m : Fin n, Finsupp.single (v m) 1) = u} →
      (Fin n → ↥(pnatIcc B)) := fun ⟨v, _, _, hsum⟩ r ↦
    ⟨v r, mem_pnatIcc.mpr (Finset.le_sup (f := PNat.val) (by
      rw [← hsum, Finsupp.mem_support_iff, Finset.sum_apply']
      refine ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ?_)
      simpa using Finset.single_le_sum (f := fun m : Fin n ↦ (Finsupp.single (v m) 1) (v r))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)))⟩
  exact Finite.of_injective emb fun _ _ h ↦
    Subtype.ext (funext fun r ↦ congrArg Subtype.val (congrFun h r))

/-- **Adin--Gessel--Reiner--Roichman Lemma 2.14**: the monomial coefficient `[x^u] F^{cyc}_{n, E}`
equals the number of pairs `(w, k) ∈ P^{cyc}_{n, E}` with weight `x_{w_1} ⋯ x_{w_n} = x^u`,
cast into `R`. -/
theorem coeff_cyclicFundamentalQSym_eq_card_pairs (R : Type*) [CommSemiring R]
    (n : ℕ) (E : Finset ℕ) (u : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff u (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R) =
      (Nat.card {p : (Fin n → ℕ+) × ℕ // IsCyclicWeaklyIncPair n E p.1 p.2 ∧
        (∑ r : Fin n, Finsupp.single (p.1 r) 1) = u} : R) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : IsEmpty {p : (Fin 0 → ℕ+) × ℕ // IsCyclicWeaklyIncPair 0 E p.1 p.2 ∧
        (∑ r : Fin 0, Finsupp.single (p.1 r) 1) = u} :=
      ⟨fun ⟨_, ⟨hn0, _⟩, _⟩ ↦ lt_irrefl 0 hn0⟩
    rw [cyclicFundamentalQSym_zero, ZeroMemClass.coe_zero, map_zero, @Nat.card_of_isEmpty _ hemp,
      Nat.cast_zero]
  · rw [← cyclicFundamentalQSym_inter_Icc R n E]
    set E' := E ∩ Finset.Icc 1 n
    have hE' : E' ⊆ Finset.Icc 1 n := Finset.inter_subset_right
    have heqv_pair :
        {p : (Fin n → ℕ+) × ℕ // IsCyclicWeaklyIncPair n E p.1 p.2 ∧
            (∑ r : Fin n, Finsupp.single (p.1 r) 1) = u} ≃
          Σ i : Finset.Icc 1 n,
            {w : Fin n → ℕ+ // IsCyclicWeaklyIncPair n E' w (Nat.cyclicShiftMod n 1 i.1) ∧
              (∑ r : Fin n, Finsupp.single (w r) 1) = u} :=
      { toFun := fun ⟨⟨w, k⟩, hw, hsum⟩ ↦
          let i : Finset.Icc 1 n :=
            ⟨Nat.cyclicShiftMod n (-1) k, Nat.cyclicShiftMod_mem_Icc hn (-1) k⟩
          have hk : Nat.cyclicShiftMod n 1 i.1 = k := by
            dsimp only [i]
            rw [Nat.cyclicShiftMod_add, show (1 : ℤ) + (-1 : ℤ) = 0 by ring,
              Nat.cyclicShiftMod_zero hw.choose_spec.1]
          ⟨i, ⟨w, hk ▸ ((isCyclicWeaklyIncPair_inter_Icc n E w k).mpr hw), hsum⟩⟩
        invFun := fun ⟨i, ⟨w, hw, hsum⟩⟩ ↦
          ⟨⟨w, Nat.cyclicShiftMod n 1 i.1⟩,
            (isCyclicWeaklyIncPair_inter_Icc n E w _).mp hw, hsum⟩
        left_inv := fun ⟨⟨w, k⟩, hw, _⟩ ↦ by
          apply Subtype.ext; ext
          · rfl
          · dsimp only
            rw [Nat.cyclicShiftMod_add, show (1 : ℤ) + (-1 : ℤ) = 0 by ring,
              Nat.cyclicShiftMod_zero hw.choose_spec.1]
        right_inv := fun ⟨i, ⟨w, hw, _⟩⟩ ↦ by
          have hi : (⟨Nat.cyclicShiftMod n (-1) (Nat.cyclicShiftMod n 1 i.1),
              Nat.cyclicShiftMod_mem_Icc hn (-1) (Nat.cyclicShiftMod n 1 i.1)⟩ :
              Finset.Icc 1 n) = i := Subtype.ext (by
            dsimp only
            rw [Nat.cyclicShiftMod_add, show (-1 : ℤ) + 1 = 0 by ring,
              Nat.cyclicShiftMod_zero i.2])
          refine Sigma.ext hi ?_
          have hk_eq : Nat.cyclicShiftMod n 1
              (Nat.cyclicShiftMod n (-1) (Nat.cyclicShiftMod n 1 i.1)) =
              Nat.cyclicShiftMod n 1 i.1 := by
            rw [Nat.cyclicShiftMod_add, show (1 : ℤ) + (-1 : ℤ) = 0 by ring,
              Nat.cyclicShiftMod_zero (Nat.cyclicShiftMod_mem_Icc hn 1 i.1)]
          exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hk_eq])).mpr rfl }
    have hfib : ∀ i : Finset.Icc 1 n,
        Finite {w : Fin n → ℕ+ // IsCyclicWeaklyIncPair n E' w (Nat.cyclicShiftMod n 1 i.1) ∧
          (∑ r : Fin n, Finsupp.single (w r) 1) = u} := fun i ↦
      @Finite.of_equiv _ _ (finite_ascentTuple_fiber n (Finset.cyclicShiftIcc n (-(i.1 : ℤ)) E') u)
        (pairFiberEquivAscent hn hE' u i).symm
    rw [Nat.card_congr heqv_pair, Nat.card_sigma, Nat.cast_sum,
      ← cQSym.coe_toQSym, toQSym_cyclicFundamentalQSym R hn hE',
      AddSubmonoidClass.coe_finsetSum, map_sum,
      Finset.sum_coe_sort (Finset.Icc 1 n) (fun i ↦
        (Nat.card {w : Fin n → ℕ+ // IsCyclicWeaklyIncPair n E' w (Nat.cyclicShiftMod n 1 i) ∧
          (∑ r : Fin n, Finsupp.single (w r) 1) = u} : R))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    let i' : Finset.Icc 1 n := ⟨i, hi⟩
    rw [coeff_fundamentalSubsetQSym_eq_natCard, Nat.card_congr (pairFiberEquivAscent hn hE' u i')]

/-- Finite variable-restriction identity: for every `n, m : ℕ` and `E : Finset ℕ`, restricting
$F^{\mathrm{cyc}}_{n, E}$ to the first `m` variables (`x_k = 0` for `k > m`) equals the finite
sum of $x_{w_1} \cdots x_{w_n}$ over `(w, k) ∈ cyclicWeaklyIncPairFinset n m E`. -/
theorem trunc_cyclicFundamentalQSym_eq_sum_pairs (R : Type*) [CommSemiring R]
    (n m : ℕ) (E : Finset ℕ) :
    (∑ u ∈ boundedSupportFinset m n,
        MvPowerSeries.monomial u
          (MvPowerSeries.coeff u (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R))) =
      ∑ p ∈ cyclicWeaklyIncPairFinset n m E,
        (MvPowerSeries.monomial (∑ r : Fin n, Finsupp.single (p.1 r) 1) (1 : R) :
          MvPowerSeries ℕ+ R) := by
  classical
  ext v
  simp only [map_sum, MvPowerSeries.coeff_monomial]
  by_cases hv : v ∈ boundedSupportFinset m n
  · have hleft : (∑ u ∈ boundedSupportFinset m n,
        if v = u then MvPowerSeries.coeff u (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R)
        else 0) = MvPowerSeries.coeff v (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R) := by
      rw [Finset.sum_ite_eq, ite_eq_left_iff]
      intro hnot
      exact absurd hv hnot
    rw [hleft, coeff_cyclicFundamentalQSym_eq_card_pairs]
    have hcard :
        (∑ p ∈ cyclicWeaklyIncPairFinset n m E,
          if v = (∑ r : Fin n, Finsupp.single (p.1 r) 1) then (1 : R) else 0) =
          (((cyclicWeaklyIncPairFinset n m E).filter
            fun p ↦ (∑ r : Fin n, Finsupp.single (p.1 r) 1) = v).card : R) := by
      simp_rw [eq_comm (a := v), Finset.sum_boole]
    rw [hcard]; congr 1
    have hsupp := (mem_boundedSupportFinset.mp hv).1
    let eqv :
        ↥((cyclicWeaklyIncPairFinset n m E).filter
            fun p ↦ (∑ r : Fin n, Finsupp.single (p.1 r) 1) = v) ≃
          {p : (Fin n → ℕ+) × ℕ // IsCyclicWeaklyIncPair n E p.1 p.2 ∧
            (∑ r : Fin n, Finsupp.single (p.1 r) 1) = v} :=
      { toFun := fun ⟨p, hp⟩ ↦
          ⟨p, (mem_cyclicWeaklyIncPairFinset.mp (Finset.mem_filter.mp hp).1).2,
            (Finset.mem_filter.mp hp).2⟩
        invFun := fun ⟨p, hp, hsum⟩ ↦ ⟨p, Finset.mem_filter.mpr
          ⟨mem_cyclicWeaklyIncPairFinset.mpr ⟨fun r ↦ mem_pnatIcc.mp (hsupp (by
            rw [← hsum, Finsupp.mem_support_iff, Finset.sum_apply']
            refine ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ?_)
            simpa using Finset.single_le_sum (f := fun j : Fin n ↦ (Finsupp.single (p.1 j) 1)
              (p.1 r)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))), hp⟩, hsum⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  · have hleft : (∑ u ∈ boundedSupportFinset m n,
        if v = u then MvPowerSeries.coeff u (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R)
        else 0) = 0 := by
      rw [Finset.sum_ite_eq, ite_eq_right_iff]
      intro hmem
      exact absurd hmem hv
    rw [hleft, Eq.comm]
    refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun hsum ↦ ?_
    exfalso; apply hv; rw [mem_boundedSupportFinset]
    have hm := (mem_cyclicWeaklyIncPairFinset.mp hp).1
    refine ⟨fun x hx ↦ ?_, by rw [hsum, map_sum]; simp⟩
    rw [hsum, Finsupp.mem_support_iff, Finset.sum_apply'] at hx
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [Finsupp.single_apply] at hr
    split_ifs at hr with hrx
    · exact hrx ▸ mem_pnatIcc.mpr (hm r)
    · exact absurd rfl hr

/-- Counting interpretation of principal specialization: `ps_m(F^{cyc}_{n, E})` equals
`|cyclicWeaklyIncPairFinset n m E|` cast into `R`. -/
theorem principalSpecialization_cyclicFundamentalQSym_eq_card_pairs (R : Type*) [CommSemiring R]
    (m n : ℕ) (E : Finset ℕ) :
    principalSpecialization R m (cQSym.toQSym R (cyclicFundamentalQSym R n E)) =
      ((cyclicWeaklyIncPairFinset n m E).card : R) := by
  classical
  have hhom : MvPowerSeries.IsHomogeneous (cyclicFundamentalQSym R n E : MvPowerSeries ℕ+ R) n :=
    cQSymHomogeneous.isHomogeneous ⟨_, cyclicFundamentalQSym_mem_homogeneous R n E⟩
  have hbound : ∀ u : ℕ+ →₀ ℕ, n < u.degree →
      MvPowerSeries.coeff u
        ((cQSym.toQSym R (cyclicFundamentalQSym R n E) : QSym R) : MvPowerSeries ℕ+ R) = 0 :=
    fun u hu ↦ by
      rw [cQSym.coe_toQSym]
      exact MvPowerSeries.IsHomogeneous.coeff_eq_zero hhom (by simpa [Finsupp.degree] using hu.ne')
  rw [principalSpecialization_eq_sum_of_bound m _ hbound, cQSym.coe_toQSym]
  have hcoeff : ∀ f : MvPowerSeries ℕ+ R,
      (∑ u ∈ boundedSupportFinset m n, MvPowerSeries.coeff u f) =
        ∑ u ∈ boundedSupportFinset m n,
          MvPowerSeries.coeff u (∑ v ∈ boundedSupportFinset m n, MvPowerSeries.monomial v
            (MvPowerSeries.coeff v f)) := fun f ↦ by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [map_sum]
    simp_rw [MvPowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq]; simp [hu]
  rw [hcoeff _, trunc_cyclicFundamentalQSym_eq_sum_pairs]
  have hsum :
      (∑ u ∈ boundedSupportFinset m n,
        MvPowerSeries.coeff u (∑ p ∈ cyclicWeaklyIncPairFinset n m E,
          (MvPowerSeries.monomial (∑ r : Fin n, Finsupp.single (p.1 r) 1) (1 : R) :
            MvPowerSeries ℕ+ R))) =
        ∑ _ ∈ cyclicWeaklyIncPairFinset n m E, (1 : R) := by
    simp_rw [map_sum, MvPowerSeries.coeff_monomial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_ite_eq', ite_eq_left_iff]
    intro hnot
    exfalso; apply hnot
    rw [mem_boundedSupportFinset]
    have hm := (mem_cyclicWeaklyIncPairFinset.mp hp).1
    refine ⟨fun x hx ↦ ?_, by rw [map_sum]; simp⟩
    rw [Finsupp.mem_support_iff, Finset.sum_apply'] at hx
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [Finsupp.single_apply] at hr
    split_ifs at hr with hrx
    · exact hrx ▸ mem_pnatIcc.mpr (hm r)
    · exact absurd rfl hr
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Principal specialization of `F^{cyc}_{n, E}` for `0 < n` and `E ⊆ [n]`:
$F^{\mathrm{cyc}}_{n, E}(1^m) = \bigl(|E| \binom{m + n - |E|}{n} + (n - |E|)
\binom{m + n - 1 - |E|}{n}\bigr) \cdot 1_R$. -/
@[simp]
theorem principalSpecialization_cyclicFundamentalQSym (R : Type*) [CommSemiring R] (m : ℕ)
    {n : ℕ} (hn : 0 < n) {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 n) :
    principalSpecialization R m (cQSym.toQSym R (cyclicFundamentalQSym R n E)) =
      ((E.card * Nat.choose (m + n - E.card) n +
        (n - E.card) * Nat.choose (m + n - 1 - E.card) n : ℕ) : R) := by
  rw [toQSym_cyclicFundamentalQSym R hn hE, map_sum]
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      principalSpecialization R m
          (fundamentalSubsetQSym R n (Finset.cyclicShiftIcc n (-(i : ℤ)) E)) =
        if i ∈ E then ((Nat.choose (m + n - E.card) n : ℕ) : R)
        else ((Nat.choose (m + n - 1 - E.card) n : ℕ) : R) := fun i hi ↦ by
    rw [← fundamentalSubsetQSym_inter_Icc,
      principalSpecialization_fundamentalSubsetQSym R m hn Finset.inter_subset_right]
    set S := Finset.cyclicShiftIcc n (-(i : ℤ)) E
    have hS_Icc : S ⊆ Finset.Icc 1 n := Finset.cyclicShiftIcc_subset_Icc hn (-(i : ℤ)) E
    have hS_card : S.card = E.card := Finset.card_cyclicShiftIcc (-(i : ℤ)) hE
    have hS_split : S ∩ Finset.Icc 1 (n - 1) = if n ∈ S then S.erase n else S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Icc]
      split_ifs with hnS
      · rw [Finset.mem_erase]
        refine ⟨fun ⟨hx, _hx1, _hxn⟩ ↦ ⟨by omega, hx⟩, fun ⟨hxne, hx⟩ ↦ ?_⟩
        have hxI := Finset.mem_Icc.mp (hS_Icc hx)
        exact ⟨hx, hxI.1, by omega⟩
      · refine ⟨fun hx ↦ hx.1, fun hx ↦ ?_⟩
        have hxI := Finset.mem_Icc.mp (hS_Icc hx)
        have hxne : x ≠ n := fun h ↦ hnS (h ▸ hx)
        exact ⟨hx, hxI.1, by omega⟩
    have hn_mem : n ∈ S ↔ i ∈ E := by
      rw [show S = Finset.cyclicShiftIcc n (-(i : ℤ)) E from rfl,
        Finset.mem_cyclicShiftIcc_iff hE (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩), neg_neg]
      have hin : Nat.cyclicShiftMod n (i : ℤ) n = i := by
        conv_lhs => arg 3; rw [← Nat.cyclicShiftMod_neg_self hn i]
        exact Nat.cyclicShiftMod_neg_cancel_right (i : ℤ) hi
      rw [hin]
    simp only [hS_split, hn_mem]
    split_ifs with hiE
    · have hnS : n ∈ S := hn_mem.mpr hiE
      have hcard_er : (S.erase n).card = E.card - 1 := by
        rw [Finset.card_erase_of_mem hnS, hS_card]
      have hE_pos : 1 ≤ E.card := Finset.card_pos.mpr ⟨i, hiE⟩
      have hE_le : E.card ≤ n := (Finset.card_le_card hE).trans_eq (by simp)
      rw [hcard_er]
      congr 2; omega
    · rw [hS_card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite]
  have hf1 : (Finset.Icc 1 n).filter (· ∈ E) = E := by
    ext x; simp only [Finset.mem_filter]; exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hE hx, hx⟩⟩
  have hf2 : ((Finset.Icc 1 n).filter (· ∉ E)).card = n - E.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n) (· ∈ E)
    rw [hf1, Nat.card_Icc] at hsum; omega
  rw [hf1, Finset.sum_const, Finset.sum_const, hf2, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_mul]

end CyclicWeaklyIncPairs

/-! ### 3. Concrete Degree-4 Checks -/

section ConcreteChecks

private theorem subsetToComp_four_eq {E : Finset ℕ} {c : Composition 4}
    (hc : (Finset.Ico 1 c.length).image c.sizeUpTo = E) :
    subsetToComp 4 E = c := by
  rw [← subsetToComp_compToSubset c, compToSubset_eq_image_sizeUpTo, hc]

/-- Stabilizer multiplicity checks and full degree-$4$ monomial cyclic quasisymmetric table. -/
theorem cyclicMonomialQSym_four_table (R : Type*) [CommSemiring R] :
    let comp4 : Composition 4 :=
      ⟨[4], fun {x} hx ↦ by simp only [List.mem_singleton] at hx; omega, by decide⟩
    let comp13 : Composition 4 :=
      ⟨[1, 3], fun {x} hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, by decide⟩
    let comp22 : Composition 4 :=
      ⟨[2, 2], fun {x} hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, by decide⟩
    let comp112 : Composition 4 :=
      ⟨[1, 1, 2], fun {x} hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, by decide⟩
    let comp1111 : Composition 4 :=
      ⟨[1, 1, 1, 1], fun {x} hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega, by decide⟩
    cyclicMonomialQSym R comp22 = (2 : R) • cyclicOrbitMonomialQSym R ⟦comp22⟧ ∧
    cyclicMonomialQSym R comp1111 = (4 : R) • cyclicOrbitMonomialQSym R ⟦comp1111⟧ ∧
    cQSym.toQSym R (cyclicMonomialQSym R comp4) = monomialSubsetQSym R 4 ∅ ∧
    cQSym.toQSym R (cyclicMonomialQSym R comp13) =
      monomialSubsetQSym R 4 {1} + monomialSubsetQSym R 4 {3} ∧
    cQSym.toQSym R (cyclicMonomialQSym R comp22) = (2 : R) • monomialSubsetQSym R 4 {2} ∧
    cQSym.toQSym R (cyclicMonomialQSym R comp112) =
      monomialSubsetQSym R 4 {1, 2} + monomialSubsetQSym R 4 {1, 3} +
        monomialSubsetQSym R 4 {2, 3} ∧
    cQSym.toQSym R (cyclicMonomialQSym R comp1111) =
      (4 : R) • monomialSubsetQSym R 4 {1, 2, 3} := by
  intro comp4 comp13 comp22 comp112 comp1111
  let comp31 : Composition 4 := Composition.rotate comp13 1
  let comp121 : Composition 4 := Composition.rotate comp112 1
  let comp211 : Composition 4 := Composition.rotate comp112 2
  have h31 : comp31.blocks = [3, 1] := by rw [Composition.rotate_blocks]; decide
  have h121 : comp121.blocks = [1, 2, 1] := by rw [Composition.rotate_blocks]; decide
  have h211 : comp211.blocks = [2, 1, 1] := by rw [Composition.rotate_blocks]; decide
  have h4_sub : subsetToComp 4 ∅ = comp4 :=
    subsetToComp_four_eq (c := comp4) (by simp [comp4, Composition.length])
  have h13_sub : subsetToComp 4 {1} = comp13 :=
    subsetToComp_four_eq (c := comp13) (by simp [comp13, Composition.sizeUpTo, Composition.length])
  have h31_sub : subsetToComp 4 {3} = comp31 :=
    subsetToComp_four_eq (c := comp31) (by simp [Composition.sizeUpTo, Composition.length, h31])
  have h22_sub : subsetToComp 4 {2} = comp22 :=
    subsetToComp_four_eq (c := comp22) (by simp [comp22, Composition.sizeUpTo, Composition.length])
  have h112_sub : subsetToComp 4 {1, 2} = comp112 :=
    subsetToComp_four_eq (c := comp112) (by
      rw [show comp112.length = 3 by decide, show Finset.Ico 1 3 = {1, 2} by decide,
        Finset.image_insert, Finset.image_singleton]
      simp [comp112, Composition.sizeUpTo])
  have h121_sub : subsetToComp 4 {1, 3} = comp121 :=
    subsetToComp_four_eq (c := comp121) (by
      rw [show comp121.length = 3 by rw [Composition.rotate_length]; decide,
        show Finset.Ico 1 3 = {1, 2} by decide, Finset.image_insert, Finset.image_singleton]
      simp [Composition.sizeUpTo, h121])
  have h211_sub : subsetToComp 4 {2, 3} = comp211 :=
    subsetToComp_four_eq (c := comp211) (by
      rw [show comp211.length = 3 by rw [Composition.rotate_length]; decide,
        show Finset.Ico 1 3 = {1, 2} by decide, Finset.image_insert, Finset.image_singleton]
      simp [Composition.sizeUpTo, h211])
  have h1111_sub : subsetToComp 4 {1, 2, 3} = comp1111 :=
    subsetToComp_four_eq (c := comp1111) (by
      rw [show comp1111.length = 4 by decide, show Finset.Ico 1 4 = {1, 2, 3} by decide,
        Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      simp [comp1111, Composition.sizeUpTo])
  have h22_stab := (cyclicMonomialQSym_eq_stabilizer_smul R (by decide : 0 < 4) comp22).2.2
  have h22_card :
      ((Finset.range comp22.length).filter fun r ↦ Composition.rotate comp22 r = comp22).card =
      2 := by
    simp only [Composition.ext_iff, Composition.rotate_blocks]
    decide
  have h1111_stab := (cyclicMonomialQSym_eq_stabilizer_smul R (by decide : 0 < 4) comp1111).2.2
  have h1111_card :
      ((Finset.range comp1111.length).filter
        fun r ↦ Composition.rotate comp1111 r = comp1111).card = 4 := by
    simp only [Composition.ext_iff, Composition.rotate_blocks]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h22_card] using h22_stab
  · simpa [h1111_card] using h1111_stab
  · rw [toQSym_cyclicMonomialQSym_pos R (by decide : 0 < 4),
      show comp4.length = 1 by decide, Finset.sum_range_one, Composition.rotate_zero,
      monomialSubsetQSym_pos R (by decide : 0 < 4), h4_sub]
  · rw [toQSym_cyclicMonomialQSym_pos R (by decide : 0 < 4),
      show comp13.length = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
      Composition.rotate_zero, monomialSubsetQSym_pos R (by decide : 0 < 4),
      monomialSubsetQSym_pos R (by decide : 0 < 4), h13_sub, h31_sub]
  · rw [toQSym_cyclicMonomialQSym_pos R (by decide : 0 < 4),
      show comp22.length = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
      Composition.rotate_zero, show Composition.rotate comp22 1 = comp22 by
        apply Composition.ext; rw [Composition.rotate_blocks]; decide,
      ← two_nsmul, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat,
      monomialSubsetQSym_pos R (by decide : 0 < 4), h22_sub]
  · rw [toQSym_cyclicMonomialQSym_pos R (by decide : 0 < 4),
      show comp112.length = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Composition.rotate_zero, monomialSubsetQSym_pos R (by decide : 0 < 4),
      monomialSubsetQSym_pos R (by decide : 0 < 4), monomialSubsetQSym_pos R (by decide : 0 < 4),
      h112_sub, h121_sub, h211_sub]
  · rw [toQSym_cyclicMonomialQSym_pos R (by decide : 0 < 4),
      show comp1111.length = 4 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, Composition.rotate_zero,
      show Composition.rotate comp1111 1 = comp1111 by
        apply Composition.ext; rw [Composition.rotate_blocks]; decide,
      show Composition.rotate comp1111 2 = comp1111 by
        apply Composition.ext; rw [Composition.rotate_blocks]; decide,
      show Composition.rotate comp1111 3 = comp1111 by
        apply Composition.ext; rw [Composition.rotate_blocks]; decide,
      monomialSubsetQSym_pos R (by decide : 0 < 4), h1111_sub,
      show (4 : R) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]

/-- Degree-$4$ check (`ex:cqsym-four`): $M^{\mathrm{cyc}}_{4, \{1, 3\}} = 2 M_{4, \{2\}}$ in
$\mathrm{QSym}(R)$. -/
theorem cyclicMonomialSubsetQSym_four_one_three (R : Type*) [CommSemiring R] :
    cQSym.toQSym R (cyclicMonomialSubsetQSym R 4 {1, 3}) =
      (2 : R) • monomialSubsetQSym R 4 {2} := by
  rw [toQSym_cyclicMonomialSubsetQSym R (by decide : 0 < 4) (by decide),
    Finset.sum_pair (by decide)]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [show Finset.cyclicShiftIcc 4 (-1 : ℤ) {1, 3} = {2, 4} by
        simp only [Finset.cyclicShiftIcc_def, Finset.image_insert, Finset.image_singleton,
          Nat.cyclicShiftMod_def]; decide,
    show Finset.cyclicShiftIcc 4 (-3 : ℤ) {1, 3} = {2, 4} by
        simp only [Finset.cyclicShiftIcc_def, Finset.image_insert, Finset.image_singleton,
          Nat.cyclicShiftMod_def]; decide,
    ← monomialSubsetQSym_inter_Icc R 4 {2, 4},
    show ({2, 4} : Finset ℕ) ∩ Finset.Icc 1 (4 - 1) = {2} by decide,
    ← two_nsmul, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat]

/-- Degree-$4$ check (`ex:cqsym-four`):
$F^{\mathrm{cyc}}_{4, \{1, 3\}} = M^{\mathrm{cyc}}_{4, \{1, 3\}} + 2 M^{\mathrm{cyc}}_{4, \{1, 2,
3\}} + M^{\mathrm{cyc}}_{4, \{1, 2, 3, 4\}} = 2 F_{4, \{1, 3\}} + 2 F_{4, \{2\}}$. -/
theorem cyclicFundamentalQSym_four_one_three (R : Type*) [CommSemiring R] :
    cyclicFundamentalQSym R 4 {1, 3} =
      cyclicMonomialSubsetQSym R 4 {1, 3} + (2 : R) • cyclicMonomialSubsetQSym R 4 {1, 2, 3} +
        cyclicMonomialSubsetQSym R 4 {1, 2, 3, 4} ∧
    cQSym.toQSym R (cyclicFundamentalQSym R 4 {1, 3}) =
      (2 : R) • fundamentalSubsetQSym R 4 {1, 3} + (2 : R) • fundamentalSubsetQSym R 4 {2} := by
  constructor
  · rw [cyclicFundamentalQSym_eq_sum R (by decide),
      show ((Finset.Icc 1 4).powerset.filter ({1, 3} ⊆ ·)) =
        {{1, 3}, {1, 2, 3}, {1, 3, 4}, {1, 2, 3, 4}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show cyclicMonomialSubsetQSym R 4 {1, 3, 4} = cyclicMonomialSubsetQSym R 4 {1, 2, 3} by
        rw [show ({1, 3, 4} : Finset ℕ) = Finset.cyclicShiftIcc 4 2 {1, 2, 3} by
              simp only [Finset.cyclicShiftIcc_def, Finset.image_insert, Finset.image_singleton,
                Nat.cyclicShiftMod_def]; decide,
          cyclicMonomialSubsetQSym_cyclicShiftIcc R 2 (by decide)],
      show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  · rw [toQSym_cyclicFundamentalQSym R (by decide : 0 < 4) (by decide),
      show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show Finset.cyclicShiftIcc 4 (-1 : ℤ) {1, 3} = {2, 4} by
          simp only [Finset.cyclicShiftIcc_def, Finset.image_insert, Finset.image_singleton,
            Nat.cyclicShiftMod_def]; decide,
      show Finset.cyclicShiftIcc 4 (-2 : ℤ) {1, 3} = {1, 3} by
          simp only [Finset.cyclicShiftIcc_def, Finset.image_insert, Finset.image_singleton,
            Nat.cyclicShiftMod_def]; decide,
      show Finset.cyclicShiftIcc 4 (-3 : ℤ) {1, 3} = {2, 4} by
          simp only [Finset.cyclicShiftIcc_def, Finset.image_insert, Finset.image_singleton,
            Nat.cyclicShiftMod_def]; decide,
      show Finset.cyclicShiftIcc 4 (-4 : ℤ) {1, 3} = {1, 3} by
          simp only [Finset.cyclicShiftIcc_def, Finset.image_insert, Finset.image_singleton,
            Nat.cyclicShiftMod_def]; decide,
      ← fundamentalSubsetQSym_inter_Icc R 4 {2, 4},
      show ({2, 4} : Finset ℕ) ∩ Finset.Icc 1 (4 - 1) = {2} by decide,
      ← fundamentalSubsetQSym_inter_Icc R 4 {1, 3},
      show ({1, 3} : Finset ℕ) ∩ Finset.Icc 1 (4 - 1) = {1, 3} by decide]
    simp only [show (2 : R) = 1 + 1 by norm_num, add_smul, one_smul]
    abel

/-- Degree-$4$ check (`ex:cqsym-four`):
$F^{\mathrm{cyc}}_{4, \{1, 3\}}(1^m) = \bigl(2\binom{m + 2}{4} + 2\binom{m + 1}{4}\bigr)
\cdot 1_R$. -/
theorem principalSpecialization_cyclicFundamentalQSym_four_one_three (R : Type*) [CommSemiring R]
    (m : ℕ) :
    principalSpecialization R m (cQSym.toQSym R (cyclicFundamentalQSym R 4 {1, 3})) =
      ((2 * Nat.choose (m + 2) 4 + 2 * Nat.choose (m + 1) 4 : ℕ) : R) := by
  rw [principalSpecialization_cyclicFundamentalQSym R m (by decide : 0 < 4) (by decide)]
  simp [show ({1, 3} : Finset ℕ).card = 2 by decide]

end ConcreteChecks

end Quasisymmetric

end PaperLib

end
