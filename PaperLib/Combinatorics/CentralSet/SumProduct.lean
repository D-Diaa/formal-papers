module

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Combinatorics.IPSet.DeltaSet

import PaperLib.Combinatorics.Ramsey.Folkman
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Additive `IP*` and `IP_r*` Sets, Stone--Čech Minimal Kernel, and Multiplicative Largeness

This module establishes the bridge between additive finite-sum largeness (`IP*`, `IP_r*`, `Δ_r*`)
and multiplicative Stone--Čech / semigroup largeness (`K(βℕ+, ·)`, multiplicative thickness,
multiplicative syndeticity, and dilated product sets `k • ℕ+ ⊆ A * A`), proved under standard Lean
axioms:

1. **Stone--Čech closure membership (`Ultrafilter`)**:
   `Ultrafilter.mem_closure_image_pure_iff`, identifying membership in the closure of `pure '' A`
   in `Ultrafilter X` with `A ∈ p`.
2. **Additive `IP*` sets and additive syndeticity (`Set`)**:
   `Set.IsIPStar.mem_of_idem_add` (every additive `IP*`-set belongs to every additive idempotent in
   `Ultrafilter S`), `Set.IsIPStar.isAddSyndeticSet` (every additive `IP*`-set is additively
   syndetic via minimal left ideals), and `Set.IsIPrStar.isAddSyndeticSet`.
3. **Multiplicative piecewise syndeticity and additive `IP_r`-sets on `ℕ+` (`Set`)**:
   `Set.IsPiecewiseSyndeticSet.isIPrSet_pnat`, using the quantitative multicolor Folkman
   theorem (`Combinatorics.exists_folkman_bound_fin`) to extract arbitrarily long additive
   `IP_n`-sets inside any multiplicatively piecewise syndetic subset of `ℕ+`.
4. **Multiplicative minimal kernel, syndeticity, and sum--product consequences (`Set`,
   `Ultrafilter`)**: `Set.IsIPrStar.mem_of_mem_minimalIdeal_mul_pnat`,
   `Ultrafilter.minimalIdeal_mul_subset_closure_pure_pnat`,
   `Set.IsIPrStar.isThickSet_mul_pnat`, `Set.IsIPrStar.isSyndeticSet_mul_pnat`,
   `Set.IsIPrStar.exists_mul_range_subset_mul_pnat`, and
   `Set.exists_nontrivial_sumProduct_witnesses`.

## Main declarations

- `Ultrafilter.mem_closure_image_pure_iff`.
- `Set.IsIPStar.mem_of_idem_add`, `Set.IsIPStar.isAddSyndeticSet`,
  `Set.IsIPrStar.isAddSyndeticSet`.
- `Set.IsPiecewiseSyndeticSet.isIPrSet_pnat`.
- `Set.IsIPrStar.mem_of_mem_minimalIdeal_mul_pnat`,
  `Ultrafilter.minimalIdeal_mul_subset_closure_pure_pnat`,
  `Set.IsIPrStar.isThickSet_mul_pnat`, `Set.IsIPrStar.isSyndeticSet_mul_pnat`,
  `Set.IsIPrStar.exists_mul_range_subset_mul_pnat`.
- `Set.exists_nontrivial_sumProduct_witnesses`.
-/

public section

open Filter Set Topology

open scoped BigOperators Nat Pointwise

/-! ### 1. Stone--Čech Closure Membership for Principal Ultrafilters -/

namespace Ultrafilter

/-- An ultrafilter `p : Ultrafilter X` belongs to `closure (pure '' A)` if and only if `A ∈ p`. -/
theorem mem_closure_image_pure_iff {X : Type*} {A : Set X} {p : Ultrafilter X} :
    p ∈ closure ((pure : X → Ultrafilter X) '' A) ↔ A ∈ p := by
  constructor
  · intro hp
    have hsub : closure ((pure : X → Ultrafilter X) '' A) ⊆ {q : Ultrafilter X | A ∈ q} :=
      (ultrafilter_isClosed_basic A).closure_subset_iff.mpr fun _ ⟨x, hxA, hx⟩ ↦
        hx ▸ Ultrafilter.mem_pure.mpr hxA
    exact hsub hp
  · intro hAp
    rw [ultrafilterBasis_is_basis.mem_closure_iff]
    rintro V ⟨B, rfl⟩ hpB
    obtain ⟨x, hxA, hxB⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hAp hpB)
    exact ⟨pure x, Ultrafilter.mem_pure.mpr hxB, x, hxA, rfl⟩

end Ultrafilter

/-! ### 2. Additive `IP*` Sets and Additive Syndeticity -/

namespace Set

section AddSemigroup

open scoped PaperLib.UltrafilterSemigroup

/-- Every additive `IP*`-set belongs to every additive idempotent ultrafilter `p + p = p`. -/
theorem IsIPStar.mem_of_idem_add {S : Type*} [AddSemigroup S] {A : Set S} (hA : A.IsIPStar)
    {p : Ultrafilter S} (hp : p + p = p) : A ∈ p := by
  rcases Ultrafilter.mem_or_compl_mem p A with hAp | hAc
  · exact hAp
  · obtain ⟨x, hx⟩ := Hindman.exists_FS_of_large p hp Aᶜ hAc
    obtain ⟨m, hmA, hmFS⟩ := hA ⟨x, fun s hs ↦ hx s hs⟩
    exact False.elim (hmFS hmA)

/-- Every additive `IP*`-set in a nonempty additive semigroup is additively syndetic. -/
theorem IsIPStar.isAddSyndeticSet {S : Type*} [AddSemigroup S] [Nonempty S] {A : Set S}
    (hA : A.IsIPStar) : Set.IsAddSyndeticSet A := by
  rw [PaperLib.Set.isAddSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty]
  intro L hL
  obtain ⟨a, haL⟩ := hL.nonempty
  let L' : Set (Ultrafilter (Multiplicative S)) :=
    (Ultrafilter.multiplicativeHomeomorph S).symm ⁻¹' L
  have hpre : Ultrafilter.multiplicativeHomeomorph S ⁻¹' L' = L := by
    ext q
    simp only [L', Set.mem_preimage, Homeomorph.symm_apply_apply]
  have hL' : Semigroup.IsMinimalLeftIdeal (Ultrafilter (Multiplicative S)) L' :=
    Ultrafilter.isMinimalLeftIdeal_preimage_multiplicativeHomeomorph_iff.mp (hpre.symm ▸ hL)
  have haL' : Ultrafilter.multiplicativeHomeomorph S a ∈ L' := by
    simp only [L', Set.mem_preimage, Homeomorph.symm_apply_apply]
    exact haL
  obtain ⟨e, heL', he_idem, _⟩ :=
    Semigroup.exists_isIdempotentElem_and_mul_eq_self_of_mem_isMinimalLeftIdeal hL' haL'
  let p : Ultrafilter S := (Ultrafilter.multiplicativeHomeomorph S).symm e
  have hpL : p ∈ L := heL'
  have hpp : p + p = p := by
    dsimp only [p]
    rw [← Ultrafilter.multiplicativeHomeomorph_symm_mul, he_idem.eq]
  exact ⟨p, hpL, hA.mem_of_idem_add hpp⟩

/-- Every additive `IP_r*`-set in a nonempty additive semigroup is additively syndetic. -/
theorem IsIPrStar.isAddSyndeticSet {S : Type*} [AddSemigroup S] [Nonempty S] {r : ℕ}
    {A : Set S} (hA : A.IsIPrStar r) : Set.IsAddSyndeticSet A :=
  hA.isIPStar.isAddSyndeticSet

end AddSemigroup

/-! ### 3. Multiplicative Piecewise Syndeticity and Additive `IP_r`-Sets on `ℕ+` -/

section SumProductPNat

open scoped PaperLib.UltrafilterSemigroup

private def iccPNatFinset (M : ℕ) : Finset ℕ+ :=
  (Finset.Icc 1 M).attach.image fun v ↦ (⟨v.1, (Finset.mem_Icc.mp v.2).1⟩ : ℕ+)

private lemma exists_leftFactor_of_mem_thick {G : Finset ℕ+} {B : Set ℕ+} {M : ℕ} {s : ℕ+}
    (hs : ∀ u ∈ iccPNatFinset M, u * s ∈ ⋃ t ∈ G, Set.leftPreimageSet t B)
    {m : ℕ} (hm : 1 ≤ m ∧ m ≤ M) :
    ∃ t ∈ G, ∃ u : ℕ+, (u : ℕ) = m ∧ t * (u * s) ∈ B := by
  let u : ℕ+ := ⟨m, hm.1⟩
  have huF : u ∈ iccPNatFinset M :=
    Finset.mem_image.mpr ⟨⟨m, Finset.mem_Icc.mpr hm⟩, Finset.mem_attach _ _, rfl⟩
  have hmem := hs u huF
  rw [Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨t, htG, hts⟩
  exact ⟨t, htG, u, rfl, Set.mem_leftPreimageSet_iff.mp hts⟩

/-- Every multiplicatively piecewise syndetic subset `B : Set ℕ+` contains an additive `IP_n`-set
for every `n : ℕ`. -/
theorem IsPiecewiseSyndeticSet.isIPrSet_pnat {B : Set ℕ+}
    (hB : Set.IsPiecewiseSyndeticSet B) (n : ℕ) : B.IsIPrSet n := by
  classical
  rw [Set.isPiecewiseSyndeticSet_iff] at hB
  obtain ⟨G, hGne, hT⟩ := hB
  obtain ⟨M, _, hfolk⟩ := Combinatorics.exists_folkman_bound_fin (κ := Fin G.card) n
  have hGpos : 0 < G.card := hGne.card_pos
  have _ : Nonempty (Fin G.card) := ⟨⟨0, hGpos⟩⟩
  obtain ⟨s, hs⟩ := Set.isThickSet_iff.mp hT (iccPNatFinset M)
  let e : G ≃ Fin G.card := G.equivFin
  let col : ℕ → Fin G.card := fun m ↦
    if hm : 1 ≤ m ∧ m ≤ M then
      let hex := exists_leftFactor_of_mem_thick hs hm
      e ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    else ⟨0, hGpos⟩
  obtain ⟨c, y, hypos, _, hmono⟩ := hfolk col
  let t₀ : ℕ+ := (e.symm c).1
  let x : Fin n → ℕ+ := fun j ↦ t₀ * s * ⟨y j, hypos j⟩
  refine Set.isIPrSet_iff.mpr ⟨x, fun u hu ↦ ?_⟩
  obtain ⟨H, ⟨j₀, hj₀H⟩, hsum⟩ := Hindman.fsFin_pnat_iff_exists_finsetSum.mp hu
  have hSpos : 0 < ∑ j ∈ H, y j :=
    lt_of_lt_of_le (hypos j₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀H)
  obtain ⟨hSleM, hcol_eq⟩ := hmono H ⟨j₀, hj₀H⟩
  have hm_range : 1 ≤ ∑ j ∈ H, y j ∧ ∑ j ∈ H, y j ≤ M := ⟨hSpos, hSleM⟩
  have hcol_sim :
      col (∑ j ∈ H, y j) =
        e ⟨Classical.choose (exists_leftFactor_of_mem_thick hs hm_range),
          (Classical.choose_spec (exists_leftFactor_of_mem_thick hs hm_range)).1⟩ :=
    dite_eq_left_of_eq_true (eq_true hm_range)
  have ht_sub :
      (⟨Classical.choose (exists_leftFactor_of_mem_thick hs hm_range),
        (Classical.choose_spec (exists_leftFactor_of_mem_thick hs hm_range)).1⟩ : G) =
      e.symm c := by
    apply e.injective
    rw [e.apply_symm_apply, ← hcol_eq]
    exact hcol_sim.symm
  have ht_eq : Classical.choose (exists_leftFactor_of_mem_thick hs hm_range) = t₀ :=
    congrArg Subtype.val ht_sub
  obtain ⟨sumPNat, hsumPNat, hmemB0⟩ :=
    (Classical.choose_spec (exists_leftFactor_of_mem_thick hs hm_range)).2
  have hmemB : t₀ * (sumPNat * s) ∈ B := ht_eq ▸ hmemB0
  have hu_eq : u = t₀ * (sumPNat * s) := by
    apply PNat.coe_inj.mp
    rw [← hsum, PNat.mul_coe, PNat.mul_coe, hsumPNat, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (t₀ : ℕ) * (s : ℕ) * y j = (t₀ : ℕ) * (y j * (s : ℕ))
    ring
  exact hu_eq ▸ hmemB

/-- Every additive `IP_n*`-set `A : Set ℕ+` belongs to every ultrafilter `p` in the multiplicative
minimal kernel `Semigroup.minimalIdeal (Ultrafilter ℕ+)`. -/
theorem IsIPrStar.mem_of_mem_minimalIdeal_mul_pnat {n : ℕ} {A : Set ℕ+} (hA : A.IsIPrStar n)
    {p : Ultrafilter ℕ+} (hp : p ∈ Semigroup.minimalIdeal (Ultrafilter ℕ+)) : A ∈ p := by
  by_contra hAp
  have hAc : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hAp
  have hps : Set.IsPiecewiseSyndeticSet Aᶜ :=
    PaperLib.Set.isPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨p, hp, hAc⟩
  obtain ⟨x, hxA, hxAc⟩ := hA (hps.isIPrSet_pnat n)
  exact hxAc hxA

end SumProductPNat

end Set

namespace Ultrafilter

open scoped PaperLib.UltrafilterSemigroup

/-- For every additive `IP_n*`-set `A : Set ℕ+`, the multiplicative minimal kernel
`Semigroup.minimalIdeal (Ultrafilter ℕ+)` is contained in `closure (pure '' A)`. -/
theorem minimalIdeal_mul_subset_closure_pure_pnat {n : ℕ} {A : Set ℕ+} (hA : A.IsIPrStar n) :
    Semigroup.minimalIdeal (Ultrafilter ℕ+) ⊆ closure ((pure : ℕ+ → Ultrafilter ℕ+) '' A) :=
  fun _ hp ↦ Ultrafilter.mem_closure_image_pure_iff.mpr (hA.mem_of_mem_minimalIdeal_mul_pnat hp)

end Ultrafilter

namespace Set

section MultiplicativeConsequences

open scoped PaperLib.UltrafilterSemigroup

/-- Every additive `IP_n*`-set `A : Set ℕ+` is multiplicatively thick in `ℕ+`. -/
theorem IsIPrStar.isThickSet_mul_pnat {n : ℕ} {A : Set ℕ+} (hA : A.IsIPrStar n) :
    Set.IsThickSet A := by
  rw [Set.isThickSet_iff]
  intro F
  obtain ⟨p, hp⟩ := Semigroup.minimalIdeal_nonempty (S := Ultrafilter ℕ+)
  have hmem : (⋂ t ∈ F, Set.leftPreimageSet t A) ∈ p :=
    (Filter.biInter_finset_mem F).mpr fun t _ ↦ Ultrafilter.mem_pure_mul_iff.mp
      (hA.mem_of_mem_minimalIdeal_mul_pnat
        (Semigroup.isTwoSidedIdeal_minimalIdeal.mul_left (pure t) hp))
  obtain ⟨s, hs⟩ := Ultrafilter.nonempty_of_mem hmem
  exact ⟨s, fun t htF ↦ Set.mem_leftPreimageSet_iff.mp (Set.mem_iInter₂.mp hs t htF)⟩

/-- Every additive `IP_n*`-set `A : Set ℕ+` is multiplicatively syndetic in `ℕ+`. -/
theorem IsIPrStar.isSyndeticSet_mul_pnat {n : ℕ} {A : Set ℕ+} (hA : A.IsIPrStar n) :
    Set.IsSyndeticSet A := by
  rw [PaperLib.Set.isSyndeticSet_iff_forall_isMinimalLeftIdeal_inter_nonempty]
  intro L hL
  obtain ⟨p, hpL⟩ := hL.nonempty
  exact ⟨p, hpL, hA.mem_of_mem_minimalIdeal_mul_pnat (hL.subset_minimalIdeal hpL)⟩

/-- For every additive `IP_n*`-set `A : Set ℕ+`, there exists `k : ℕ+` such that the entire
multiplicative ray `Set.range (fun m : ℕ+ ↦ k * m)` is contained in `A * A`. -/
theorem IsIPrStar.exists_mul_range_subset_mul_pnat {n : ℕ} {A : Set ℕ+} (hA : A.IsIPrStar n) :
    ∃ k : ℕ+, Set.range (fun m : ℕ+ ↦ k * m) ⊆ A * A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (not_isIPrStar_zero A hA)
  · let F : Finset ℕ+ := (Finset.Icc 1 n).attach.image fun j ↦
      ⟨n ! / j.1, Nat.div_pos
        (Nat.le_trans (Finset.mem_Icc.mp j.2).2 (Nat.self_le_factorial n))
        (Finset.mem_Icc.mp j.2).1⟩
    obtain ⟨c, hc⟩ := Set.isThickSet_iff.mp hA.isThickSet_mul_pnat F
    let k : ℕ+ := ⟨(c : ℕ) * n !, Nat.mul_pos c.2 (Nat.factorial_pos n)⟩
    refine ⟨k, ?_⟩
    rintro _ ⟨m, rfl⟩
    let x : Fin n → ℕ+ := fun _ ↦ m
    have hx_ip : ({s : ℕ+ | Hindman.FSFin x s} : Set ℕ+).IsIPrSet n :=
      Set.isIPrSet_iff.mpr ⟨x, fun _ h ↦ h⟩
    obtain ⟨s, hsA, hsFS⟩ := hA hx_ip
    obtain ⟨H, hHne, hsum⟩ := Hindman.fsFin_pnat_iff_exists_finsetSum.mp hsFS
    have hH_card : H.card ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨hHne.card_pos, (Finset.card_le_univ H).trans_eq (Fintype.card_fin n)⟩
    let z : ℕ+ := ⟨n ! / H.card, Nat.div_pos
      (Nat.le_trans (Finset.mem_Icc.mp hH_card).2 (Nat.self_le_factorial n))
      (Finset.mem_Icc.mp hH_card).1⟩
    have hzF : z ∈ F := Finset.mem_image.mpr ⟨⟨H.card, hH_card⟩, Finset.mem_attach _ _, rfl⟩
    have hkm_eq : k * m = (z * c) * s := by
      apply PNat.coe_inj.mp
      have hs_val : (s : ℕ) = H.card * (m : ℕ) := by
        simpa [x, Finset.sum_const, smul_eq_mul] using hsum.symm
      have hdvd : H.card ∣ n ! :=
        Nat.dvd_factorial (Finset.mem_Icc.mp hH_card).1 (Finset.mem_Icc.mp hH_card).2
      simp only [k, z, PNat.mul_coe, hs_val]
      calc
        (c : ℕ) * n ! * (m : ℕ) = (c : ℕ) * ((n ! / H.card) * H.card) * (m : ℕ) := by
          rw [Nat.div_mul_cancel hdvd]
        _ = n ! / H.card * (c : ℕ) * (H.card * (m : ℕ)) := by ring
    change k * m ∈ A * A
    rw [hkm_eq]
    exact Set.mul_mem_mul (hc z hzF) hsA

end MultiplicativeConsequences

/-! ### 4. Concrete Sum--Product Separation Witnesses on `ℕ+` -/

section Witnesses

open scoped PaperLib.UltrafilterSemigroup

/-- Concrete positive and negative sum--product witnesses on `ℕ+`:
1. For every `m : ℕ+`, the multiple set `E_m = {x : ℕ+ | (m : ℕ) ∣ (x : ℕ)}` is additively
   `IP_{(m : ℕ)}*`, hence `Semigroup.minimalIdeal (Ultrafilter ℕ+) ⊆ closure (pure '' E_m)`,
   multiplicatively thick, multiplicatively syndetic, and satisfies
   `Set.range (fun y : ℕ+ ↦ (m * m) * y) ⊆ E_m * E_m`.
2. The set `O = {x : ℕ+ | Odd (x : ℕ)}` is neither additively `IP_2*` nor multiplicatively syndetic
   nor multiplicatively thick.
-/
theorem exists_nontrivial_sumProduct_witnesses :
    (∀ m : ℕ+,
      ({x : ℕ+ | (m : ℕ) ∣ (x : ℕ)} : Set ℕ+).IsIPrStar (m : ℕ) ∧
        Semigroup.minimalIdeal (Ultrafilter ℕ+) ⊆
          closure ((pure : ℕ+ → Ultrafilter ℕ+) '' {x : ℕ+ | (m : ℕ) ∣ (x : ℕ)}) ∧
        Set.IsThickSet {x : ℕ+ | (m : ℕ) ∣ (x : ℕ)} ∧
        Set.IsSyndeticSet {x : ℕ+ | (m : ℕ) ∣ (x : ℕ)} ∧
        Set.range (fun y : ℕ+ ↦ (m * m) * y) ⊆
          {x : ℕ+ | (m : ℕ) ∣ (x : ℕ)} * {x : ℕ+ | (m : ℕ) ∣ (x : ℕ)}) ∧
    (¬ ({x : ℕ+ | Odd (x : ℕ)} : Set ℕ+).IsIPrStar 2 ∧
      ¬ Set.IsThickSet ({x : ℕ+ | Odd (x : ℕ)} : Set ℕ+) ∧
      ¬ Set.IsSyndeticSet ({x : ℕ+ | Odd (x : ℕ)} : Set ℕ+)) := by
  refine ⟨fun m ↦ ?_, ?_⟩
  · have hE_eq : ({x : ℕ+ | (m : ℕ) ∣ (x : ℕ)} : Set ℕ+) = (m • (Set.univ : Set ℕ+)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
      constructor
      · rintro ⟨q, hq⟩
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hq
          · exact hqp
        exact ⟨⟨q, hqpos⟩, Set.mem_univ _, PNat.coe_inj.mp hq.symm⟩
      · rintro ⟨y, -, rfl⟩
        exact ⟨y, by simp [smul_eq_mul]⟩
    have hE_ip : ({x : ℕ+ | (m : ℕ) ∣ (x : ℕ)} : Set ℕ+).IsIPrStar (m : ℕ) := by
      rw [hE_eq]
      exact Set.isIPrStar_pnat_smul_univ m
    refine ⟨hE_ip, Ultrafilter.minimalIdeal_mul_subset_closure_pure_pnat hE_ip,
      hE_ip.isThickSet_mul_pnat, hE_ip.isSyndeticSet_mul_pnat, ?_⟩
    rintro _ ⟨y, rfl⟩
    refine ⟨m, ⟨1, (mul_one (m : ℕ)).symm⟩, m * y, ⟨y, rfl⟩, ?_⟩
    apply PNat.coe_inj.mp
    simp only [PNat.mul_coe]
    ring
  · have hO_not_ip : ¬ ({x : ℕ+ | Odd (x : ℕ)} : Set ℕ+).IsIPrStar 2 := by
      intro h
      let x : Fin 2 → ℕ+ := fun _ ↦ 2
      obtain ⟨s, hsO, hsFS⟩ :=
        h (B := {s : ℕ+ | Hindman.FSFin x s}) ⟨x, fun _ hfs ↦ hfs⟩
      obtain ⟨H, _, hsum⟩ := Hindman.fsFin_pnat_iff_exists_finsetSum.mp hsFS
      have hs_eq : (s : ℕ) = H.card * 2 := by
        simpa [x, Finset.sum_const, smul_eq_mul] using hsum.symm
      rw [Set.mem_ofPred_eq, hs_eq] at hsO
      exact Nat.not_odd_iff_even.mpr ⟨H.card, by omega⟩ hsO
    have hO_not_thick : ¬ Set.IsThickSet ({x : ℕ+ | Odd (x : ℕ)} : Set ℕ+) := by
      intro h
      obtain ⟨s, hs⟩ := Set.isThickSet_iff.mp h {2}
      have hs2 : Odd ((2 * s : ℕ+) : ℕ) := hs 2 (Finset.mem_singleton_self 2)
      rw [PNat.mul_coe] at hs2
      exact Nat.not_odd_iff_even.mpr (even_two_mul (s : ℕ)) hs2
    have hO_not_synd : ¬ Set.IsSyndeticSet ({x : ℕ+ | Odd (x : ℕ)} : Set ℕ+) := by
      rw [Set.isSyndeticSet_iff_not_isThickSet_compl, not_not, Set.isThickSet_iff]
      intro F
      refine ⟨2, fun t _ ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, PNat.mul_coe, Nat.not_odd_iff_even]
      exact mul_comm (t : ℕ) 2 ▸ even_two_mul (t : ℕ)
    exact ⟨hO_not_ip, hO_not_thick, hO_not_synd⟩

end Witnesses

end Set
