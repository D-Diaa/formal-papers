module

public import PaperLib.FieldTheory.GaloisGroups.UnicriticalWreath.Kummer
public import PaperLib.FieldTheory.KummerExtension.Correspondence

import Mathlib.FieldTheory.KummerExtension

/-!
# Arboreal Galois Wreath Isomorphisms for Unicritical Polynomials

Building on `PaperLib.FieldTheory.GaloisGroups.UnicriticalWreath.Kummer` and
`PaperLib.FieldTheory.KummerExtension.Correspondence`, this module completes the arboreal Galois
classification for unicritical polynomials $f(X) = X^d + c \in K[X]$ with $(d : K) \ne 0$ and
wandering critical point $0$:

1. **Kummer step and exact level degree formulas**:
   Combining `Polynomial.unicritical_kummer_independence` with `TauCeti.finrank_kummerField` yields
   the step degree $[E_{n+1} : E_n] = d^{d^n}$ over $E_n = (\mathrm{RatFunc}\,K)(\xi)(f^{-n}(t))$
   (`Polynomial.finrank_adjoin_iteratedPreimage_step`), the cyclotomic tower degree
   $[E_n : (\mathrm{RatFunc}\,K)(\xi)] = d^{\sum_{k=0}^{n-1} d^k}$
   (`Polynomial.finrank_adjoin_iteratedPreimage_over_cyclotomic`), and for $n \ge 1$ the full
   level-$n$ degree
   $[(\mathrm{RatFunc}\,K)(f^{-n}(t)) : \mathrm{RatFunc}\,K] =
   |I_K(\xi)| \cdot d^{\sum_{k=0}^{n-1} d^k}$
   (`Polynomial.finrank_adjoin_iteratedPreimage_ratFunc`).
2. **Exact arboreal Galois isomorphisms onto $G_Q^{P_I}$ and $W_Q$**:
   Comparing finite-depth truncations of the closed subgroups `(arborealGalHom T).range` and
   `TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ)` proves
   `Polynomial.range_arborealGalHom_unicritical_ratFunc` and yields the group isomorphisms
   `Polynomial.unicriticalArborealMulEquiv` onto $G_Q^{P_I}$ and
   `Polynomial.unicriticalArborealFixingMulEquiv` onto $W_Q$, together with their specializations
   to `Polynomial.iteratedPreimageField` and their transport to any purely transcendental
   extension $L = K(t)$ (`Polynomial.unicriticalArborealMulEquivOfAdjoinEqTop`,
   `Polynomial.unicriticalArborealFixingMulEquivOfAdjoinEqTop`).
3. **Positive and sharpness witnesses**:
   Wandering realization for $X^d + 1$ over $\mathbb{Q}$ ($d \ge 1$) and sharpness counterexamples
   showing that dropping the wandering hypothesis at $c = 0$ breaks Kummer independence for $X^2$
   over $\mathbb{F}_5$.

## Main declarations

* `Polynomial.adjoin_iteratedPreimage_le_succ`
* `Polynomial.finrank_adjoin_iteratedPreimage_step`
* `Polynomial.finrank_adjoin_iteratedPreimage_over_cyclotomic`
* `Polynomial.finrank_adjoin_iteratedPreimage_ratFunc`
* `Polynomial.range_arborealGalHom_unicritical_ratFunc`
* `Polynomial.unicriticalArborealMulEquiv`
* `Polynomial.map_fixingSubgroup_arborealGalHom_unicritical_ratFunc`
* `Polynomial.unicriticalArborealFixingMulEquiv`
* `Polynomial.exists_unicriticalArborealMulEquiv_iteratedPreimageField`
* `Polynomial.range_arborealGalHom_unicritical_of_adjoin_eq_top`
* `Polynomial.unicriticalArborealMulEquivOfAdjoinEqTop`
* `Polynomial.unicriticalArborealFixingMulEquivOfAdjoinEqTop`
* `Polynomial.injective_iterate_X_pow_add_one_zero_rat`
* `Polynomial.not_injective_iterate_X_pow_zero`
* `Polynomial.not_unicritical_kummer_independence_X_sq_zmod5`
-/

@[expose] public section

open Polynomial IntermediateField Module

namespace Polynomial

/-! ### 1. Kummer Step and Level Degree Formulas -/

section KummerStepAndDegrees

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E]

/-- Whenever the level-$(n+1)$ iterated preimage polynomial of $X^d + c$ splits over $E$, the
level-$n$ subfield over $(\mathrm{RatFunc}\,K)(\xi)$ is contained in the level-$(n+1)$ subfield. -/
theorem adjoin_iteratedPreimage_le_succ {d : ℕ} [NeZero d] (c : K) (ξ : E) (n : ℕ)
    (hsplit : ((iteratedPreimagePoly d (X ^ d + C c) 1 (n + 1) (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    IntermediateField.adjoin (RatFunc K)⟮ξ⟯
        ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) ≤
      IntermediateField.adjoin (RatFunc K)⟮ξ⟯
        ((iteratedPreimagePoly d (X ^ d + C c) 1 (n + 1) (RatFunc.X : RatFunc K)).rootSet E) := by
  set f : K[X] := X ^ d + C c
  set h := isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c
  set ht := RatFunc.transcendental_X (K := K)
  set F := (RatFunc K)⟮ξ⟯
  refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
  have hdvd := iteratedPreimagePoly_one_dvd_map_succ h (one_le_pow₀ (NeZero.pos d)) ht hw
  have hpoly_eq := iteratedPreimagePoly_one_X_pow_add_C (NeZero.pos d) c w
  have hsplit_w : (iteratedPreimagePoly d f 1 1 w).Splits :=
    hsplit.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (n + 1) ht)) hdvd
  have hdeg_pos : 0 < (iteratedPreimagePoly d f 1 1 w).natDegree := by
    rw [hpoly_eq, natDegree_X_pow_sub_C]; exact NeZero.pos d
  have hrc_pos : 0 < (iteratedPreimagePoly d f 1 1 w).roots.card := by
    rw [splits_iff_card_roots.mp hsplit_w]; exact hdeg_pos
  obtain ⟨z, hz_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hrc_pos
  have hz_root1 : (iteratedPreimagePoly d f 1 1 w).IsRoot z :=
    (mem_roots (by rw [hpoly_eq]; exact X_pow_sub_C_ne_zero (NeZero.pos d) _)).mp hz_mem
  have hz_mem_succ :
      z ∈ (iteratedPreimagePoly d f 1 (n + 1) (RatFunc.X : RatFunc K)).rootSet E := by
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (n + 1) ht), aeval_def, eval₂_eq_eval_map]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz_root1
  have hz_pow : z ^ d + algebraMap K E c = w := by
    rw [hpoly_eq, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz_root1
    rw [hz_root1, sub_add_cancel]
  rw [← hz_pow]
  have hc_mem : algebraMap K E c ∈ IntermediateField.adjoin F
      ((iteratedPreimagePoly d f 1 (n + 1) (RatFunc.X : RatFunc K)).rootSet E) := by
    have hcF : algebraMap K E c = algebraMap F E (algebraMap (RatFunc K) F
        (algebraMap K (RatFunc K) c)) :=
      IsScalarTower.algebraMap_apply K (RatFunc K) E c
    rw [hcF]
    exact IntermediateField.algebraMap_mem _ _
  exact add_mem (pow_mem (IntermediateField.subset_adjoin F _ hz_mem_succ) d) hc_mem

/-- **Exact Kummer step degree** $[E_{n+1} : E_n] = d^{d^n}$ over
$E_n = (\mathrm{RatFunc}\,K)(\xi)(f^{-n}(t))$ when $0$ is wandering under $x \mapsto x^d + c$. -/
theorem finrank_adjoin_iteratedPreimage_step {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d) (n : ℕ)
    (hsplit : ((iteratedPreimagePoly d (X ^ d + C c) 1 (n + 1) (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    finrank (IntermediateField.adjoin (RatFunc K)⟮ξ⟯
        ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E))
      (IntermediateField.extendScalars
        (adjoin_iteratedPreimage_le_succ c ξ n hsplit)) = d ^ (d ^ n) := by
  classical
  set f : K[X] := X ^ d + C c
  set h := isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c
  set ht := RatFunc.transcendental_X (K := K)
  set F : IntermediateField (RatFunc K) E := (RatFunc K)⟮ξ⟯
  set Fn := iteratedPreimagePoly d f 1 n (RatFunc.X : RatFunc K)
  set Fn1 := iteratedPreimagePoly d f 1 (n + 1) (RatFunc.X : RatFunc K)
  set Rn := Fn.rootSet E
  set Rn1 := Fn1.rootSet E
  set En : IntermediateField F E := IntermediateField.adjoin F Rn
  set En1 : IntermediateField F E := IntermediateField.adjoin F Rn1
  have hle : En ≤ En1 := adjoin_iteratedPreimage_le_succ c ξ n hsplit
  have hsplit_n : (Fn.map (algebraMap (RatFunc K) E)).Splits :=
    splits_iteratedPreimagePoly_of_succ (NeZero.pos d) h n ht hsplit
  -- `En` contains the primitive `d`-th root of unity `ξ`, hence `HasEnoughRootsOfUnity En d`.
  let ξ_En : En := algebraMap F En ⟨ξ, mem_adjoin_simple_self (RatFunc K) ξ⟩
  have hξ_En : IsPrimitiveRoot ξ_En d :=
    (isPrimitiveRoot_adjoinSimple (L := RatFunc K) hξ).map_of_injective
      (algebraMap F En).injective
  have _ : HasEnoughRootsOfUnity En d := ⟨⟨ξ_En, hξ_En⟩, rootsOfUnity.isCyclic En d⟩
  -- Define the radicand units `u w := w - c ∈ Enˣ` and subgroup `Δ := ⟨u w : w ∈ Rn⟩`.
  let cEn : En := algebraMap F En (algebraMap (RatFunc K) F (algebraMap K (RatFunc K) c))
  have hcEn_val : (cEn : E) = algebraMap K E c :=
    (IsScalarTower.algebraMap_apply K (RatFunc K) E c).symm
  have hwc_ne : ∀ w : Rn, (⟨w.1, IntermediateField.subset_adjoin F Rn w.2⟩ - cEn : En) ≠ 0 :=
    fun w h0 ↦ sub_algebraMap_ne_zero_of_transcendental
      (transcendental_of_mem_rootSet_iteratedPreimagePoly h n ht w.2) c
      (by simpa [hcEn_val] using congrArg (Subtype.val : En → E) h0)
  let u : Rn → Enˣ := fun w ↦ Units.mk0 (⟨w.1, IntermediateField.subset_adjoin F Rn w.2⟩ - cEn)
    (hwc_ne w)
  have hu_val : ∀ w : Rn, ((u w : En) : E) = (w : E) - algebraMap K E c := fun w ↦ by
    simp [u, hcEn_val]
  let Δ : Subgroup Enˣ := Subgroup.closure (Set.range u)
  -- Every generator `u w` has a `d`-th root in `Rn1 ⊆ En1`, hence every `a ∈ Δ` has one in `En1`.
  have hu_root : ∀ w : Rn, ∃ z : E, z ∈ En1 ∧ z ^ d = algebraMap En E (u w) := fun w ↦ by
    have hdvd := iteratedPreimagePoly_one_dvd_map_succ h (one_le_pow₀ (NeZero.pos d)) ht w.2
    have hpoly_eq := iteratedPreimagePoly_one_X_pow_add_C (NeZero.pos d) c (w : E)
    have hsplit_w : (iteratedPreimagePoly d f 1 1 (w : E)).Splits :=
      hsplit.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (n + 1) ht)) hdvd
    have hrc_pos : 0 < (iteratedPreimagePoly d f 1 1 (w : E)).roots.card := by
      rw [splits_iff_card_roots.mp hsplit_w, hpoly_eq, natDegree_X_pow_sub_C]; exact NeZero.pos d
    obtain ⟨z, hz_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hrc_pos
    have hz_root1 : (iteratedPreimagePoly d f 1 1 (w : E)).IsRoot z :=
      (mem_roots (by rw [hpoly_eq]; exact X_pow_sub_C_ne_zero (NeZero.pos d) _)).mp hz_mem
    have hz_mem1 : z ∈ Rn1 := by
      rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (n + 1) ht), aeval_def,
        eval₂_eq_eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz_root1
    refine ⟨z, IntermediateField.subset_adjoin F Rn1 hz_mem1, ?_⟩
    rw [hpoly_eq, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz_root1
    exact hz_root1.trans (hu_val w).symm
  have hΔ_le_rad :
      Δ ≤ PaperLib.IntermediateField.radicandSubgroup d (IntermediateField.extendScalars hle) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨z, hz1, hzpow⟩ := hu_root w
    exact PaperLib.IntermediateField.mem_radicandSubgroup_iff.mpr ⟨z, hz1, hzpow⟩
  have hroots : ∀ a ∈ Δ, ∃ x : E, x ^ d = algebraMap En E a := fun a ha ↦ by
    obtain ⟨x, _, hx⟩ := PaperLib.IntermediateField.mem_radicandSubgroup_iff.mp (hΔ_le_rad ha)
    exact ⟨x, hx⟩
  -- Identify `IntermediateField.extendScalars hle` with `TauCeti.kummerField E d Δ`.
  have hfield_eq : IntermediateField.extendScalars hle = TauCeti.kummerField E d Δ := by
    refine le_antisymm ?_
      ((PaperLib.IntermediateField.kummerField_le_iff_le_radicandSubgroup hroots).mpr hΔ_le_rad)
    intro z hz
    have hsub : En1 ≤ (TauCeti.kummerField E d Δ).restrictScalars F := by
      refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
      let w : Rn := iteratedPreimageParent h ht n ⟨x, hx⟩
      have hx1 : x ∈ (iteratedPreimagePoly d f 1 1 (w : E)).rootSet E :=
        (iteratedPreimageParent_eq_iff h ht n ⟨x, hx⟩ w).mp rfl
      have hxpow : x ^ d = algebraMap En E (u w) := by
        have h0 := aeval_eq_zero_of_mem_rootSet hx1
        rw [iteratedPreimagePoly_one_X_pow_add_C (NeZero.pos d) c (w : E), map_sub, map_pow,
          aeval_X, aeval_C, sub_eq_zero] at h0
        exact h0.trans (hu_val w).symm
      exact TauCeti.mem_kummerField_of_pow_eq (Subgroup.subset_closure ⟨w, rfl⟩) hxpow
    exact hsub hz
  -- Compute `relIndex` of `(Enˣ)^d` in `Δ` via `(Rn → Multiplicative (ZMod d)) ≃* Δ ⧸ P|_Δ`.
  set P := (powMonoidHom d : Enˣ →* Enˣ).range
  have _ : Fintype Rn := Fn.rootSetFintype E
  have hcard_Rn : Fintype.card Rn = d ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact card_rootSet_iteratedPreimagePoly_X_pow_add_C (NeZero.pos d) hdK c n ht hsplit_n
  let q : Δ →* Δ ⧸ P.subgroupOf Δ := QuotientGroup.mk' (P.subgroupOf Δ)
  let Φ : (Rn → Multiplicative (ZMod d)) →* Δ ⧸ P.subgroupOf Δ :=
    { toFun := fun g ↦
        q ⟨∏ w : Rn, (u w) ^ (Multiplicative.toAdd (g w)).val,
          Subgroup.prod_mem Δ fun w _ ↦ Subgroup.pow_mem Δ (Subgroup.subset_closure ⟨w, rfl⟩) _⟩
      map_one' := by
        have h1 : (∏ w : Rn,
            (u w) ^ (Multiplicative.toAdd ((1 : Rn → Multiplicative (ZMod d)) w)).val) = 1 := by
          simp
        exact congrArg q (Subtype.ext h1) |>.trans (map_one q)
      map_mul' := fun g₁ g₂ ↦ by
        rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        rw [Subgroup.mem_subgroupOf]
        change (∏ w : Rn, (u w) ^ (Multiplicative.toAdd ((g₁ * g₂) w)).val)⁻¹ *
          ((∏ w : Rn, (u w) ^ (Multiplicative.toAdd (g₁ w)).val) *
            (∏ w : Rn, (u w) ^ (Multiplicative.toAdd (g₂ w)).val)) ∈ P
        have hprod : (∏ w : Rn, (u w) ^ (Multiplicative.toAdd ((g₁ * g₂) w)).val)⁻¹ *
            ((∏ w : Rn, (u w) ^ (Multiplicative.toAdd (g₁ w)).val) *
              (∏ w : Rn, (u w) ^ (Multiplicative.toAdd (g₂ w)).val)) =
            (∏ w : Rn, (u w) ^ (((Multiplicative.toAdd (g₁ w)).val +
              (Multiplicative.toAdd (g₂ w)).val) / d)) ^ d := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
            ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          have hadd : (Multiplicative.toAdd ((g₁ * g₂) w)).val =
              ((Multiplicative.toAdd (g₁ w)).val + (Multiplicative.toAdd (g₂ w)).val) % d := by
            simpa [Pi.mul_apply, toAdd_mul] using
              ZMod.val_add (Multiplicative.toAdd (g₁ w)) (Multiplicative.toAdd (g₂ w))
          set a := (Multiplicative.toAdd (g₁ w)).val
          set b := (Multiplicative.toAdd (g₂ w)).val
          rw [hadd, ← pow_add, ← pow_mul, inv_mul_eq_iff_eq_mul, ← pow_add,
            mul_comm ((a + b) / d)]
          -- Rewrite `a + b = (a + b) % d + d * ((a + b) / d)`.
          rw [show (a + b) % d + d * ((a + b) / d) = a + b from Nat.mod_add_div (a + b) d]
        rw [hprod]
        exact ⟨_, rfl⟩ }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    change q ⟨∏ w : Rn, (u w) ^ (Multiplicative.toAdd (g w)).val, _⟩ = 1 at hg
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hg
    obtain ⟨v, hv⟩ := hg
    have hpow : ∃ v' : Enˣ,
        (∏ w : Rn, ((w : E) - algebraMap K E c) ^ ((Multiplicative.toAdd (g w)).val : ℤ)) =
          ((v' : En) : E) ^ d := by
      refine ⟨v, ?_⟩
      let ψ : Enˣ →* E := (En.subtype : En →* E).comp (Units.coeHom En)
      have hval := congrArg ψ hv
      simp only [ψ, MonoidHom.comp_apply, Units.coeHom_apply, powMonoidHom_apply,
        map_pow, map_prod] at hval
      change ((v : En) : E) ^ d = ∏ x, ((u x : En) : E) ^ (Multiplicative.toAdd (g x)).val at hval
      refine (Finset.prod_congr rfl fun w _ ↦ ?_).trans hval.symm
      rw [zpow_natCast, hu_val w]
    have hdvd := unicritical_kummer_independence hdK c hwand hξ n hsplit_n
      (fun w ↦ ((Multiplicative.toAdd (g w)).val : ℤ)) (by convert hpow)
    ext w
    have hdvd_nat : d ∣ (Multiplicative.toAdd (g w)).val := Int.ofNat_dvd.mp (hdvd w)
    have hval0 : (Multiplicative.toAdd (g w)).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_nat (ZMod.val_lt _)
    have hzero : Multiplicative.toAdd (g w) = 0 := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (g w)), hval0, Nat.cast_zero]
    exact Multiplicative.toAdd.injective (hzero.trans toAdd_one.symm)
  have hΦ_surj : Function.Surjective Φ := by
    rcases eq_or_ne d 1 with rfl | hd1
    · intro x
      obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep x
      refine ⟨1, ?_⟩
      rw [map_one]
      symm
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr ⟨a, by simp⟩)
    · have _ : Fact (1 < d) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne d, hd1⟩⟩
      rw [← MonoidHom.range_eq_top, eq_top_iff]
      rintro x -
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      change q a ∈ Φ.range
      have hgen : ∀ y (hy : y ∈ Δ), q ⟨y, hy⟩ ∈ Φ.range := fun y hy ↦ by
        refine Subgroup.closure_induction (p := fun y hy ↦ q ⟨y, hy⟩ ∈ Φ.range)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨w, rfl⟩
          refine ⟨Function.update 1 w (Multiplicative.ofAdd (1 : ZMod d)), ?_⟩
          apply congrArg q
          apply Subtype.ext
          change (∏ v : Rn, (u v) ^ (Multiplicative.toAdd
            (Function.update (1 : Rn → Multiplicative (ZMod d)) w
              (Multiplicative.ofAdd (1 : ZMod d)) v)).val) = u w
          rw [Finset.prod_eq_single w (fun v _ hne ↦ by simp [hne])
            (fun hnot ↦ absurd (Finset.mem_univ w) hnot)]
          simp [ZMod.val_one]
        · exact ⟨1, map_one Φ⟩
        · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂
          rw [show (⟨y₁ * y₂, Subgroup.mul_mem _ hy₁ hy₂⟩ : Δ) = ⟨y₁, hy₁⟩ * ⟨y₂, hy₂⟩ from rfl,
            map_mul]
          exact Φ.range.mul_mem ih₁ ih₂
        · intro y₁ hy₁ ih₁
          rw [show (⟨y₁⁻¹, Subgroup.inv_mem _ hy₁⟩ : Δ) = ⟨y₁, hy₁⟩⁻¹ from rfl, map_inv]
          exact Φ.range.inv_mem ih₁
      exact hgen a.1 a.2
  have hrel : P.relIndex Δ = d ^ (d ^ n) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card,
      ← Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩), Nat.card_pi]
    simp [hcard_Rn]
  have _ : P.IsFiniteRelIndex Δ := ⟨by rw [hrel]; exact pow_ne_zero _ (NeZero.ne d)⟩
  rw [hfield_eq, TauCeti.finrank_kummerField hroots, hrel]

/-- **Exact level-$n$ tower degree over $(\mathrm{RatFunc}\,K)(\xi)$**:
$[E_n : (\mathrm{RatFunc}\,K)(\xi)] = d^{\sum_{k=0}^{n-1} d^k}$. -/
theorem finrank_adjoin_iteratedPreimage_over_cyclotomic {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0)
    (c : K) (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d) (n : ℕ)
    (hsplit : ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    finrank (RatFunc K)⟮ξ⟯
      (IntermediateField.adjoin (RatFunc K)⟮ξ⟯
        ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E)) =
      d ^ (∑ k ∈ Finset.range n, d ^ k) := by
  set f : K[X] := X ^ d + C c
  set h := isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c
  set ht := RatFunc.transcendental_X (K := K)
  set F : IntermediateField (RatFunc K) E := (RatFunc K)⟮ξ⟯
  induction n with
  | zero =>
    have hbot : IntermediateField.adjoin F
        ((iteratedPreimagePoly d f 1 0 (RatFunc.X : RatFunc K)).rootSet E) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      intro z hz
      have hz0 := aeval_eq_zero_of_mem_rootSet hz
      rw [iteratedPreimagePoly_zero, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz0
      rw [hz0]
      exact (⊥ : IntermediateField F E).algebraMap_mem
        (algebraMap (RatFunc K) F (RatFunc.X : RatFunc K))
    rw [hbot, IntermediateField.finrank_bot, Finset.range_zero, Finset.sum_empty, pow_zero]
  | succ m ih =>
    have hsplit_m : ((iteratedPreimagePoly d f 1 m (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E)).Splits :=
      splits_iteratedPreimagePoly_of_succ (NeZero.pos d) h m ht hsplit
    have hle := adjoin_iteratedPreimage_le_succ c ξ m hsplit
    have hstep := finrank_adjoin_iteratedPreimage_step hdK c hwand hξ m hsplit
    set Em : IntermediateField F E := IntermediateField.adjoin F
      ((iteratedPreimagePoly d f 1 m (RatFunc.X : RatFunc K)).rootSet E)
    set Em1 : IntermediateField F E := IntermediateField.adjoin F
      ((iteratedPreimagePoly d f 1 (m + 1) (RatFunc.X : RatFunc K)).rootSet E)
    have _ : Module.Free F Em := Module.Free.of_divisionRing F Em
    have _ : Module.Free Em (IntermediateField.extendScalars hle) :=
      Module.Free.of_divisionRing Em (IntermediateField.extendScalars hle)
    have hmul :
        finrank F Em * finrank Em (IntermediateField.extendScalars hle) = finrank F Em1 := by
      let e : (IntermediateField.extendScalars hle) ≃ₐ[F] Em1 :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      rw [← e.toLinearEquiv.finrank_eq]
      exact Module.finrank_mul_finrank F Em (IntermediateField.extendScalars hle)
    rw [← hmul, ih hsplit_m, hstep, Finset.sum_range_succ, pow_add]

/-- For $n \ge 1$, the level-$n$ preimage field over `RatFunc K` contains $\xi$ and agrees as a
set with the level-$n$ preimage field over $(\mathrm{RatFunc}\,K)(\xi)$. -/
private lemma carrier_adjoin_iteratedPreimage_eq {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    {ξ : E} (hξ : IsPrimitiveRoot ξ d) {n : ℕ} (hn : 1 ≤ n)
    (hsplit : ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) : Set E) =
      (IntermediateField.adjoin (RatFunc K)⟮ξ⟯
        ((iteratedPreimagePoly d (X ^ d + C c) 1 n
          (RatFunc.X : RatFunc K)).rootSet E) : Set E) := by
  set f : K[X] := X ^ d + C c
  set h := isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c
  set ht := RatFunc.transcendental_X (K := K)
  set F : IntermediateField (RatFunc K) E := (RatFunc K)⟮ξ⟯
  set Ln := IntermediateField.adjoin (RatFunc K)
    ((iteratedPreimagePoly d f 1 n (RatFunc.X : RatFunc K)).rootSet E)
  set En := IntermediateField.adjoin F
    ((iteratedPreimagePoly d f 1 n (RatFunc.X : RatFunc K)).rootSet E)
  have hle_L : ∀ m : ℕ, ((iteratedPreimagePoly d f 1 (m + 1) (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits →
      IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d f 1 m (RatFunc.X : RatFunc K)).rootSet E) ≤
      IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d f 1 (m + 1) (RatFunc.X : RatFunc K)).rootSet E) := fun m hsp ↦ by
    refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
    have hdvd := iteratedPreimagePoly_one_dvd_map_succ h (one_le_pow₀ (NeZero.pos d)) ht hw
    have hpoly_eq := iteratedPreimagePoly_one_X_pow_add_C (NeZero.pos d) c w
    have hsplit_w : (iteratedPreimagePoly d f 1 1 w).Splits :=
      hsp.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (m + 1) ht)) hdvd
    have hrc_pos : 0 < (iteratedPreimagePoly d f 1 1 w).roots.card := by
      rw [splits_iff_card_roots.mp hsplit_w, hpoly_eq, natDegree_X_pow_sub_C]; exact NeZero.pos d
    obtain ⟨z, hz_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hrc_pos
    have hz_root1 : (iteratedPreimagePoly d f 1 1 w).IsRoot z :=
      (mem_roots (by rw [hpoly_eq]; exact X_pow_sub_C_ne_zero (NeZero.pos d) _)).mp hz_mem
    have hz_mem1 : z ∈ (iteratedPreimagePoly d f 1 (m + 1) (RatFunc.X : RatFunc K)).rootSet E := by
      rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (m + 1) ht), aeval_def,
        eval₂_eq_eval_map]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz_root1
    have hz_pow : z ^ d + algebraMap K E c = w := by
      rw [hpoly_eq, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz_root1
      rw [hz_root1, sub_add_cancel]
    rw [← hz_pow, IsScalarTower.algebraMap_apply K (RatFunc K) E c]
    exact add_mem (pow_mem (IntermediateField.subset_adjoin (RatFunc K) _ hz_mem1) d)
      (IntermediateField.algebraMap_mem _ _)
  -- By induction down from `n` to `1`, `L_1 ≤ L_n` and `F_1` splits in `L_1`.
  have h1_le_and_split :
      IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d f 1 1 (RatFunc.X : RatFunc K)).rootSet E) ≤ Ln ∧
      ((iteratedPreimagePoly d f 1 1 (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E)).Splits := by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨le_rfl, hsplit⟩
      · have hsp_m := splits_iteratedPreimagePoly_of_succ (NeZero.pos d) h m ht hsplit
        have ⟨h1m, hsp1⟩ := ih (Nat.pos_of_ne_zero hm0) hsp_m
        exact ⟨h1m.trans (hle_L m hsplit), hsp1⟩
  have hL1_sf := IntermediateField.adjoin_rootSet_isSplittingField h1_le_and_split.2
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_splits_iteratedPreimagePoly_X_pow_add_C
    hdK c ht hL1_sf.splits
  have hζE : IsPrimitiveRoot (ζ : E) d := hζ.map_of_injective (algebraMap _ E).injective
  obtain ⟨k, _, hk⟩ := hζE.eq_pow_of_pow_eq_one hξ.pow_eq_one
  have hξ_mem : ξ ∈ Ln := by
    rw [← hk]
    exact pow_mem (h1_le_and_split.1 ζ.2) k
  ext x
  constructor
  · intro hx
    have hle : Ln ≤ En.restrictScalars (RatFunc K) :=
      IntermediateField.adjoin_le_iff.mpr fun w hw ↦ IntermediateField.subset_adjoin F _ hw
    exact hle hx
  · intro hx
    have hF_le : F ≤ Ln := IntermediateField.adjoin_simple_le_iff.mpr hξ_mem
    let LnF : IntermediateField F E :=
      { carrier := (Ln : Set E)
        add_mem' := Ln.add_mem'
        zero_mem' := Ln.zero_mem'
        mul_mem' := Ln.mul_mem'
        one_mem' := Ln.one_mem'
        inv_mem' := Ln.inv_mem'
        algebraMap_mem' := fun y ↦ hF_le y.2 }
    have hle : En ≤ LnF := IntermediateField.adjoin_le_iff.mpr fun w hw ↦
      IntermediateField.subset_adjoin (RatFunc K) _ hw
    exact hle hx

/-- **Exact level-$n$ degree over `RatFunc K`** for $n \ge 1$:
$[(\mathrm{RatFunc}\,K)(f^{-n}(t)) : \mathrm{RatFunc}\,K] =
|I_K(\xi)| \cdot d^{\sum_{k=0}^{n-1} d^k}$. -/
theorem finrank_adjoin_iteratedPreimage_ratFunc {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d) {n : ℕ} (hn : 1 ≤ n)
    (hsplit : ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    finrank (RatFunc K)
      (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E)) =
      Nat.card (cyclotomicGalImage K hξ) * d ^ (∑ k ∈ Finset.range n, d ^ k) := by
  set F : IntermediateField (RatFunc K) E := (RatFunc K)⟮ξ⟯
  set Ln := IntermediateField.adjoin (RatFunc K)
    ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E)
  set En := IntermediateField.adjoin F
    ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E)
  have hcar : (Ln : Set E) = (En : Set E) := carrier_adjoin_iteratedPreimage_eq hdK c hξ hn hsplit
  let e : Ln ≃ₐ[RatFunc K] En :=
    { toFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hcar x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (Set.ext_iff.mp hcar x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hdL : (d : RatFunc K) ≠ 0 := by
    rw [show (d : RatFunc K) = algebraMap K (RatFunc K) (d : K) by simp]
    exact (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hdK
  rw [e.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank (RatFunc K) F En,
    finrank_adjoin_isPrimitiveRoot_eq_card_cyclotomicGalImage hdL hξ,
    cyclotomicGalImage_ratFunc_eq hξ,
    finrank_adjoin_iteratedPreimage_over_cyclotomic hdK c hwand hξ n hsplit]

end KummerStepAndDegrees

/-! ### 2. Arboreal Galois Isomorphisms onto $G_Q^{P_I}$ and $W_Q$ -/

section ArborealIsomorphism

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra (RatFunc K) E]
  [IsScalarTower K (RatFunc K) E]

/-- If $E$ is generated over $L$ by the union of root sets of polynomials splitting in $E$, then
$E / L$ is normal. -/
private lemma normal_of_adjoin_iUnion_rootSet_eq_top {L : Type*} [Field L] [Algebra L E]
    {P : ℕ → L[X]} (hsplit : ∀ n, ((P n).map (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L (⋃ n : ℕ, (P n).rootSet E) = ⊤) :
    Normal L E := by
  have hsup : (⨆ n : ℕ, IntermediateField.adjoin L ((P n).rootSet E)) = ⊤ := by
    rwa [← IntermediateField.adjoin_iUnion]
  have hnorm_top : Normal L (⊤ : IntermediateField L E) := by
    rw [← hsup]
    exact IntermediateField.normal_iSup (h := fun n ↦
      Normal.of_isSplittingField (p := P n)
        (hFEp := IntermediateField.adjoin_rootSet_isSplittingField (hsplit n)))
  exact Normal.of_algEquiv (IntermediateField.topEquiv (F := L) (E := E))

/-- **Exact arboreal Galois image over `RatFunc K`**: for a unicritical polynomial
$f(X) = X^d + c \in K[X]$ with $(d : K) \ne 0$ and wandering critical point $0$, under any
radical-coherent preimage-tree labeling `T` over $E / \mathrm{RatFunc}\,K$ generated by all
iterated preimages, `(arborealGalHom T).range` equals
`TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ)`. -/
theorem range_arborealGalHom_unicritical_ratFunc {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
      (RatFunc.transcendental_X (K := K)) E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) =
        ⊤) :
    (arborealGalHom T).range = TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ) := by
  let f : K[X] := X ^ d + C c
  let h := isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c
  let ht := RatFunc.transcendental_X (K := K)
  set I := cyclotomicGalImage K hξ
  set H := (arborealGalHom T).range
  set G := TreeAut.unicriticalWreathSubgroup d I
  have hle : H ≤ G := by
    rintro _ ⟨σ, rfl⟩
    simpa [I, G, cyclotomicGalImage_ratFunc_eq hξ] using
      arborealGalHom_mem_unicriticalWreathSubgroup hξ hcoh σ
  have hH_closed : IsClosed (H : Set (TreeAut (Fin d))) :=
    isClosed_range_arborealGalHom (NeZero.pos d) T hgen
  have _ : Normal (RatFunc K) E := normal_of_adjoin_iUnion_rootSet_eq_top hsplit hgen
  refine le_antisymm hle fun g hg ↦ ?_
  have hg_cl : g ∈ H.topologicalClosure := by
    rw [TreeAut.mem_topologicalClosure_subgroup_iff]
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have h1 : TreeAut.truncHom 0 g = 1 := Subsingleton.elim _ _
      rw [h1]; exact Subgroup.one_mem _
    · have hmap_le : H.map (TreeAut.truncHom n) ≤ G.map (TreeAut.truncHom n) :=
        Subgroup.map_mono hle
      set Fn := iteratedPreimagePoly d f 1 n (RatFunc.X : RatFunc K)
      set Ln := IntermediateField.adjoin (RatFunc K) (Fn.rootSet E)
      have hsf_n : IsSplittingField (RatFunc K) Ln Fn :=
        IntermediateField.adjoin_rootSet_isSplittingField (hsplit n)
      have _ : Normal (RatFunc K) Ln := Normal.of_isSplittingField Fn
      have _ : FiniteDimensional (RatFunc K) Ln := IsSplittingField.finiteDimensional Ln Fn
      have hsep_n : Fn.Separable :=
        separable_iteratedPreimagePoly_X_pow_add_C (NeZero.pos d) hdK c n ht
      have _ : Algebra.IsSeparable (RatFunc K) Ln :=
        (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun x hx ↦
          hsep_n.of_dvd (minpoly.dvd (RatFunc K) x (aeval_eq_zero_of_mem_rootSet hx))
      have _ : IsGalois (RatFunc K) Ln := ⟨⟩
      let res : (E ≃ₐ[RatFunc K] E) →* (Ln ≃ₐ[RatFunc K] Ln) :=
        AlgEquiv.restrictNormalHom Ln
      have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective E
      let tr : (E ≃ₐ[RatFunc K] E) →* TruncatedTreeAut (Fin d) n :=
        (TreeAut.truncHom n).comp (arborealGalHom T)
      have hker_eq : res.ker = tr.ker := by
        ext σ
        dsimp only [res]
        rw [AlgEquiv.ker_restrictNormalHom, IntermediateField.mem_fixingSubgroup_iff,
          MonoidHom.mem_ker]
        constructor
        · intro hfix
          apply TruncatedTreeAut.bottomHom_injective
          ext1 v
          apply (T.levelEquiv n).injective
          dsimp only [tr]
          rw [MonoidHom.comp_apply, TruncatedTreeAut.bottomHom_truncHom, levelHom_arborealGalHom,
            map_one, Equiv.Perm.one_apply]
          exact Subtype.ext (hfix _ ⟨⟨_, IntermediateField.subset_adjoin (RatFunc K) _
            (T.levelEquiv n v).2⟩, rfl⟩)
        · rintro htr1 _ ⟨⟨x, hx⟩, rfl⟩
          have heqF : Ln ≤ (IntermediateField.fixedField (Subgroup.zpowers σ)) := by
            refine IntermediateField.adjoin_le_iff.mpr fun y hy ↦ ?_
            change ∀ τ : Subgroup.zpowers σ, τ.1 y = y
            rintro ⟨τ, hτ⟩
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
            have hfix_y : σ y = y := by
              obtain ⟨v, hv⟩ := (T.levelEquiv n).surjective ⟨y, hy⟩
              have hbot := congrArg (fun u : TruncatedTreeAut (Fin d) n ↦
                TruncatedTreeAut.bottomHom u v) htr1
              dsimp only [tr] at hbot
              rw [MonoidHom.comp_apply, TruncatedTreeAut.bottomHom_truncHom, map_one,
                Equiv.Perm.one_apply] at hbot
              have hval := congrArg (fun z : Fn.rootSet E ↦ (z : E))
                ((levelHom_arborealGalHom T n σ v).symm.trans (congrArg (T.levelEquiv n) hbot))
              simpa [congrArg Subtype.val hv] using hval
            have hpow : ∀ m : ℤ, (σ ^ m) y = y := fun m ↦ by
              induction m using Int.induction_on with
              | zero => simp
              | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix_y, ih]
              | pred m ih =>
                have hinv : σ⁻¹ y = y :=
                  σ.injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
                    hfix_y])
                rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
            exact hpow k
          exact (heqF hx) ⟨σ, Subgroup.mem_zpowers σ⟩
      have hcard_H : Nat.card (H.map (TreeAut.truncHom n)) =
          Nat.card I * d ^ (∑ k ∈ Finset.range n, d ^ k) := by
        have hrange : H.map (TreeAut.truncHom n) = tr.range := by
          ext p; simp [H, tr]
        rw [hrange]
        let e1 := QuotientGroup.quotientKerEquivRange tr
        let e2 := QuotientGroup.quotientKerEquivOfSurjective res hres_surj
        let e3 := QuotientGroup.quotientMulEquivOfEq hker_eq
        rw [← Nat.card_congr e1.toEquiv, ← Nat.card_congr e3.toEquiv, Nat.card_congr e2.toEquiv,
          IsGalois.card_aut_eq_finrank (RatFunc K) Ln,
          finrank_adjoin_iteratedPreimage_ratFunc hdK c hwand hξ hn_pos (hsplit n)]
      have hcard_G : Nat.card (G.map (TreeAut.truncHom n)) =
          Nat.card I * d ^ (∑ k ∈ Finset.range n, d ^ k) :=
        TreeAut.card_map_truncHom_unicriticalWreathSubgroup d I hn_pos
      have hmap_eq : H.map (TreeAut.truncHom n) = G.map (TreeAut.truncHom n) := by
        have hfin : (G.map (TreeAut.truncHom n) : Set (TruncatedTreeAut (Fin d) n)).Finite :=
          Set.toFinite _
        exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hmap_le
          (by
            change Nat.card ↥(G.map (TreeAut.truncHom n)) ≤ Nat.card ↥(H.map (TreeAut.truncHom n))
            rw [hcard_H, hcard_G]) hfin)
      rw [hmap_eq]
      exact ⟨g, hg, rfl⟩
  have hcl_eq : (H.topologicalClosure : Set (TreeAut (Fin d))) = (H : Set (TreeAut (Fin d))) := by
    rw [Subgroup.topologicalClosure_coe, hH_closed.closure_eq]
  exact (Set.ext_iff.mp hcl_eq g).mp hg_cl

/-- **Full unicritical arboreal Galois isomorphism onto $G_Q^{P_I}$**:
$\mathrm{Aut}_{\mathrm{RatFunc}\,K}(E) \simeq G_Q^{P_I}$. -/
noncomputable def unicriticalArborealMulEquiv {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
      (RatFunc.transcendental_X (K := K)) E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) =
        ⊤) :
    (E ≃ₐ[RatFunc K] E) ≃* TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ) :=
  (MulEquiv.ofBijective (arborealGalHom T).rangeRestrict
    ⟨fun _ _ h ↦ arborealGalHom_injective T hgen (congrArg Subtype.val h),
      (arborealGalHom T).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr
      (range_arborealGalHom_unicritical_ratFunc hdK c hwand hξ T hcoh hsplit hgen))

/-- Pointwise evaluation of `Polynomial.unicriticalArborealMulEquiv`. -/
@[simp, grind =]
theorem coe_unicriticalArborealMulEquiv_apply {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
      (RatFunc.transcendental_X (K := K)) E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
    (σ : E ≃ₐ[RatFunc K] E) :
    (unicriticalArborealMulEquiv hdK c hwand hξ T hcoh hsplit hgen σ : TreeAut (Fin d)) =
      arborealGalHom T σ := rfl

/-- The image of the cyclotomic-fixing subgroup under `arborealGalHom T` equals the iterated
translation wreath subgroup $W_Q$. -/
theorem map_fixingSubgroup_arborealGalHom_unicritical_ratFunc {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0)
    (c : K) (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
      (RatFunc.transcendental_X (K := K)) E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) =
        ⊤) :
    ((RatFunc K)⟮ξ⟯.fixingSubgroup).map (arborealGalHom T) =
      TreeAut.iteratedWreathSubgroup (Fin d) (TreeAut.translationPermSubgroup d) := by
  have hrange := range_arborealGalHom_unicritical_ratFunc hdK c hwand hξ T hcoh hsplit hgen
  ext g
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (arborealGalHom_mem_iteratedWreathSubgroup_translation_iff hξ hcoh σ).mpr hσ
  · intro hgW
    have hgG : g ∈ TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ) :=
      TreeAut.iteratedWreathSubgroup_le_cosetWreathSubgroup
        (TreeAut.translationPermSubgroup_le_affinePermSubgroup d _)
        (TreeAut.translationPermSubgroup_normal_in_affinePermSubgroup d _) hgW
    rw [← hrange] at hgG
    obtain ⟨σ, rfl⟩ := hgG
    exact ⟨σ, (arborealGalHom_mem_iteratedWreathSubgroup_translation_iff hξ hcoh σ).mp hgW, rfl⟩

/-- **Cyclotomic-fixing arboreal Galois isomorphism onto $W_Q$**:
$\mathrm{Aut}_{(\mathrm{RatFunc}\,K)(\xi)}(E) \simeq W_Q$. -/
noncomputable def unicriticalArborealFixingMulEquiv {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
      (RatFunc.transcendental_X (K := K)) E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) =
        ⊤) :
    (E ≃ₐ[(RatFunc K)⟮ξ⟯] E) ≃*
      TreeAut.iteratedWreathSubgroup (Fin d) (TreeAut.translationPermSubgroup d) :=
  ((RatFunc K)⟮ξ⟯.fixingSubgroupEquiv).symm.trans <|
    (Subgroup.equivMapOfInjective ((RatFunc K)⟮ξ⟯.fixingSubgroup) (arborealGalHom T)
      (arborealGalHom_injective T hgen)).trans <|
      MulEquiv.subgroupCongr
        (map_fixingSubgroup_arborealGalHom_unicritical_ratFunc hdK c hwand hξ T hcoh hsplit hgen)

/-- Pointwise evaluation of `Polynomial.unicriticalArborealFixingMulEquiv`. -/
@[simp, grind =]
theorem coe_unicriticalArborealFixingMulEquiv_apply {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
      (RatFunc.transcendental_X (K := K)) E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) = ⊤)
    (σ : E ≃ₐ[(RatFunc K)⟮ξ⟯] E) :
    (unicriticalArborealFixingMulEquiv hdK c hwand hξ T hcoh hsplit hgen σ : TreeAut (Fin d)) =
      arborealGalHom T (((RatFunc K)⟮ξ⟯.fixingSubgroupEquiv).symm σ).1 := rfl

end ArborealIsomorphism

section IteratedPreimageFieldAndTranscendental

/-- **`iteratedPreimageField` specialization**: for any field $K$, $d \ge 1$ with $(d : K) \ne 0$,
and $c \in K$ with wandering critical point $0$, the infinite preimage field
$K_\infty = \mathrm{iteratedPreimageField}\,d\,(X^d + C\,c)\,1\,t$ contains a primitive $d$-th root
of unity $\xi$ and admits a radical-coherent labeling `T` realizing the exact isomorphisms
$\mathrm{Aut}_{\mathrm{RatFunc}\,K}(K_\infty) \simeq G_Q^{P_I}$ and
$\mathrm{Aut}_{(\mathrm{RatFunc}\,K)(\xi)}(K_\infty) \simeq W_Q$. -/
theorem exists_unicriticalArborealMulEquiv_iteratedPreimageField {K : Type*} [Field K]
    {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0)) :
    let E := iteratedPreimageField d (X ^ d + C c) 1 (RatFunc.X : RatFunc K)
    ∃ (ξ : E) (hξ : IsPrimitiveRoot ξ d)
      (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
        (RatFunc.transcendental_X (K := K)) E),
      IsRadicalCoherent T ξ ∧
      (arborealGalHom T).range = TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ) ∧
      Nonempty ((E ≃ₐ[RatFunc K] E) ≃*
        TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ)) ∧
      Nonempty ((E ≃ₐ[(RatFunc K)⟮ξ⟯] E) ≃*
        TreeAut.iteratedWreathSubgroup (Fin d) (TreeAut.translationPermSubgroup d)) := by
  intro E
  have hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits :=
    splits_iteratedPreimagePoly_iteratedPreimageField d (X ^ d + C c) 1 (RatFunc.X : RatFunc K)
  have hgen : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) =
        ⊤ :=
    adjoin_iUnion_rootSet_iteratedPreimageField_eq_top d (X ^ d + C c) 1 (RatFunc.X : RatFunc K)
  obtain ⟨ξ, hξ⟩ := exists_isPrimitiveRoot_of_splits_iteratedPreimagePoly_X_pow_add_C hdK c
    (RatFunc.transcendental_X (K := K)) (hsplit 1)
  obtain ⟨T, hcoh⟩ := exists_isRadicalCoherent_preimageTreeLabeling hdK c
    (RatFunc.transcendental_X (K := K)) hξ hsplit
  exact ⟨ξ, hξ, T, hcoh,
    range_arborealGalHom_unicritical_ratFunc hdK c hwand hξ T hcoh hsplit hgen,
    ⟨unicriticalArborealMulEquiv hdK c hwand hξ T hcoh hsplit hgen⟩,
    ⟨unicriticalArborealFixingMulEquiv hdK c hwand hξ T hcoh hsplit hgen⟩⟩

/-- **General purely transcendental arboreal Galois image**: for any extension $L / K$ with
$L = K(t)$ for a transcendental element $t \in L$, transporting along
`RatFunc.algEquivOfTranscendental t ht` yields
`(arborealGalHom T).range = TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ)`. -/
theorem range_arborealGalHom_unicritical_of_adjoin_eq_top {K L E : Type*} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c) ht E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n t).map
      (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n t).rootSet E) = ⊤) :
    (arborealGalHom T).range = TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ) := by
  let eL : RatFunc K ≃ₐ[K] L :=
    (RatFunc.algEquivOfTranscendental t ht).trans
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  have heL_X : eL (RatFunc.X : RatFunc K) = t := by
    change ((RatFunc.algEquivOfTranscendental t ht RatFunc.X :
      IntermediateField.adjoin K ({t} : Set L)) : L) = t
    exact RatFunc.algEquivOfTranscendental_X t ht
  let _ : Algebra (RatFunc K) E := ((algebraMap L E).comp eL.toRingHom).toAlgebra
  have _ : IsScalarTower K (RatFunc K) E := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap K E a = algebraMap L E (eL (algebraMap K (RatFunc K) a))
    rw [eL.commutes a, IsScalarTower.algebraMap_apply K L E]
  have hpoly_map : ∀ n : ℕ,
      (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map eL.toRingHom =
        iteratedPreimagePoly d (X ^ d + C c) 1 n t := fun n ↦ by
    have hdeg := (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c).natDegree_left_le
    rw [iteratedPreimagePoly_one_right hdeg, iteratedPreimagePoly_one_right hdeg,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    refine congrArg₂ (· - ·) ?_ (congrArg C heL_X)
    congr 1; exact RingHom.ext fun a ↦ eL.commutes a
  have hroot_eq : ∀ n : ℕ,
      (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E =
        (iteratedPreimagePoly d (X ^ d + C c) 1 n t).rootSet E := fun n ↦ by
    ext z
    have hmapE : (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E) =
        (iteratedPreimagePoly d (X ^ d + C c) 1 n t).map (algebraMap L E) := by
      rw [← hpoly_map n, Polynomial.map_map]; rfl
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero (isRationalMapPair_X_pow_add_C_one
          (NeZero.pos d) c) n (RatFunc.transcendental_X (K := K))),
      mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero (isRationalMapPair_X_pow_add_C_one
          (NeZero.pos d) c) n ht),
      aeval_def, eval₂_eq_eval_map, aeval_def, eval₂_eq_eval_map, hmapE]
  let T' : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c)
      (RatFunc.transcendental_X (K := K)) E :=
    { levelEquiv := fun n ↦
        (T.levelEquiv n).trans (Equiv.subtypeEquivRight fun z ↦ by rw [hroot_eq n])
      parent_levelEquiv := fun n v x ↦ Subtype.ext (by
        have hp := congrArg Subtype.val (T.parent_levelEquiv n v x)
        simp only [coe_iteratedPreimageParent, map_add, map_pow, aeval_X, aeval_C,
          aeval_one, div_one] at hp ⊢
        change ((T.levelEquiv (n + 1)) ⟨v.toList ++ [x], _⟩ : E) ^ d + algebraMap K E c =
          ((T.levelEquiv n) v : E)
        exact hp) }
  have hcoh' : IsRadicalCoherent T' ξ := fun n v j ↦ hcoh n v j
  have hsplit' : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits := fun n ↦ by
    have hmapE : (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E) =
        (iteratedPreimagePoly d (X ^ d + C c) 1 n t).map (algebraMap L E) := by
      rw [← hpoly_map n, Polynomial.map_map]; rfl
    exact hmapE.symm ▸ hsplit n
  have hgen' : IntermediateField.adjoin (RatFunc K)
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n (RatFunc.X : RatFunc K)).rootSet E) =
        ⊤ := by
    rw [eq_top_iff]; intro x _
    have hsub : IntermediateField.adjoin L
        (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n t).rootSet E) ≤
        { carrier := (IntermediateField.adjoin (RatFunc K)
            (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n
              (RatFunc.X : RatFunc K)).rootSet E) : Set E)
          add_mem' := add_mem
          zero_mem' := zero_mem _
          mul_mem' := mul_mem
          one_mem' := one_mem _
          inv_mem' := fun {_} hx ↦ inv_mem hx
          algebraMap_mem' := fun y ↦ by
            have hy : algebraMap L E y = algebraMap (RatFunc K) E (eL.symm y) := by
              change algebraMap L E y = algebraMap L E (eL (eL.symm y))
              rw [eL.apply_symm_apply]
            rw [hy]
            exact IntermediateField.algebraMap_mem _ _ } :=
      IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        exact IntermediateField.subset_adjoin (RatFunc K) _
          (Set.mem_iUnion.mpr ⟨n, (hroot_eq n).symm ▸ hn⟩)
    exact hsub (hgen ▸ IntermediateField.mem_top)
  have hrange' := range_arborealGalHom_unicritical_ratFunc hdK c hwand hξ T' hcoh' hsplit' hgen'
  rw [← hrange']
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    let σ' : E ≃ₐ[RatFunc K] E :=
      { σ.toRingEquiv with
        commutes' := fun r ↦ by
          change σ (algebraMap L E (eL r)) = algebraMap L E (eL r)
          exact σ.commutes (eL r) }
    refine ⟨σ', TreeAut.ext fun w ↦ ?_⟩
    have h1 : TreeAut.levelHom w.length (arborealGalHom T' σ') ⟨w, rfl⟩ =
        TreeAut.levelHom w.length (arborealGalHom T σ) ⟨w, rfl⟩ := by
      apply (T'.levelEquiv w.length).injective
      apply Subtype.ext
      have hL := congrArg Subtype.val (levelHom_arborealGalHom T' w.length σ' ⟨w, rfl⟩)
      have hR := congrArg Subtype.val (levelHom_arborealGalHom T w.length σ ⟨w, rfl⟩)
      exact hL.trans hR.symm
    have h2 := congrArg List.Vector.toList h1
    exact (TreeAut.levelHom_toList w.length (arborealGalHom T' σ') ⟨w, rfl⟩).symm.trans
      (h2.trans (TreeAut.levelHom_toList w.length (arborealGalHom T σ) ⟨w, rfl⟩))
  · rintro ⟨σ', rfl⟩
    let σ : E ≃ₐ[L] E :=
      { σ'.toRingEquiv with
        commutes' := fun y ↦ by
          have hy : algebraMap L E y = algebraMap (RatFunc K) E (eL.symm y) := by
            change algebraMap L E y = algebraMap L E (eL (eL.symm y))
            rw [eL.apply_symm_apply]
          rw [hy]
          exact σ'.commutes (eL.symm y) }
    refine ⟨σ, TreeAut.ext fun w ↦ ?_⟩
    have h1 : TreeAut.levelHom w.length (arborealGalHom T σ) ⟨w, rfl⟩ =
        TreeAut.levelHom w.length (arborealGalHom T' σ') ⟨w, rfl⟩ := by
      apply (T.levelEquiv w.length).injective
      apply Subtype.ext
      have hL := congrArg Subtype.val (levelHom_arborealGalHom T w.length σ ⟨w, rfl⟩)
      have hR := congrArg Subtype.val (levelHom_arborealGalHom T' w.length σ' ⟨w, rfl⟩)
      exact hL.trans hR.symm
    have h2 := congrArg List.Vector.toList h1
    exact (TreeAut.levelHom_toList w.length (arborealGalHom T σ) ⟨w, rfl⟩).symm.trans
      (h2.trans (TreeAut.levelHom_toList w.length (arborealGalHom T' σ') ⟨w, rfl⟩))

/-- **General purely transcendental unicritical arboreal isomorphism onto $G_Q^{P_I}$**:
for $L = K(t)$ purely transcendental over $K$, $\mathrm{Aut}_L(E) \simeq G_Q^{P_I}$. -/
noncomputable def unicriticalArborealMulEquivOfAdjoinEqTop {K L E : Type*} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c) ht E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n t).map
      (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n t).rootSet E) = ⊤) :
    (E ≃ₐ[L] E) ≃* TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ) :=
  (MulEquiv.ofBijective (arborealGalHom T).rangeRestrict
    ⟨fun _ _ h ↦ arborealGalHom_injective T hgen (congrArg Subtype.val h),
      (arborealGalHom T).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr
      (range_arborealGalHom_unicritical_of_adjoin_eq_top hdK c hwand ht htop hξ T hcoh hsplit
        hgen))

/-- **General purely transcendental cyclotomic-fixing arboreal isomorphism onto $W_Q$**:
for $L = K(t)$ purely transcendental over $K$, $\mathrm{Aut}_{L(\xi)}(E) \simeq W_Q$. -/
noncomputable def unicriticalArborealFixingMulEquivOfAdjoinEqTop {K L E : Type*} [Field K]
    [Field L] [Algebra K L] [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {d : ℕ} [NeZero d] (hdK : (d : K) ≠ 0) (c : K)
    (hwand : Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + c)^[m] 0))
    {t : L} (ht : Transcendental K t) (htop : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    {ξ : E} (hξ : IsPrimitiveRoot ξ d)
    (T : PreimageTreeLabeling (isRationalMapPair_X_pow_add_C_one (NeZero.pos d) c) ht E)
    (hcoh : IsRadicalCoherent T ξ)
    (hsplit : ∀ n : ℕ, ((iteratedPreimagePoly d (X ^ d + C c) 1 n t).map
      (algebraMap L E)).Splits)
    (hgen : IntermediateField.adjoin L
      (⋃ n : ℕ, (iteratedPreimagePoly d (X ^ d + C c) 1 n t).rootSet E) = ⊤) :
    (E ≃ₐ[L⟮ξ⟯] E) ≃*
      TreeAut.iteratedWreathSubgroup (Fin d) (TreeAut.translationPermSubgroup d) :=
  (L⟮ξ⟯.fixingSubgroupEquiv).symm.trans <|
    (Subgroup.equivMapOfInjective (L⟮ξ⟯.fixingSubgroup) (arborealGalHom T)
      (arborealGalHom_injective T hgen)).trans <|
      MulEquiv.subgroupCongr <| by
        have hrange := range_arborealGalHom_unicritical_of_adjoin_eq_top hdK c hwand ht htop hξ T
          hcoh hsplit hgen
        ext g
        constructor
        · rintro ⟨σ, hσ, rfl⟩
          exact (arborealGalHom_mem_iteratedWreathSubgroup_translation_iff hξ hcoh σ).mpr hσ
        · intro hgW
          have hgG : g ∈ TreeAut.unicriticalWreathSubgroup d (cyclotomicGalImage K hξ) :=
            TreeAut.iteratedWreathSubgroup_le_cosetWreathSubgroup
              (TreeAut.translationPermSubgroup_le_affinePermSubgroup d _)
              (TreeAut.translationPermSubgroup_normal_in_affinePermSubgroup d _) hgW
          rw [← hrange] at hgG
          obtain ⟨σ, rfl⟩ := hgG
          exact ⟨σ, (arborealGalHom_mem_iteratedWreathSubgroup_translation_iff hξ hcoh σ).mp hgW,
            rfl⟩

end IteratedPreimageFieldAndTranscendental

/-! ### 3. Positive and Sharpness Witnesses -/

section Witnesses

/-- **Wandering realization over $\mathbb{Q}$**: for every $d \ge 1$, the critical orbit of $0$
under $x \mapsto x^d + 1$ over $\mathbb{Q}$ is strictly increasing, hence injective (wandering). -/
theorem injective_iterate_X_pow_add_one_zero_rat {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (fun m : ℕ ↦ (fun x : ℚ ↦ x ^ d + 1)^[m] 0) := by
  have hge0 : ∀ m : ℕ, 0 ≤ (fun x : ℚ ↦ x ^ d + 1)^[m] 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      positivity
  have hstep : ∀ m : ℕ, (fun x : ℚ ↦ x ^ d + 1)^[m] 0 < (fun x : ℚ ↦ x ^ d + 1)^[m + 1] 0 := by
    intro m
    rw [Function.iterate_succ_apply']
    cases m with
    | zero =>
      simp [zero_pow (by omega : d ≠ 0)]
    | succ k =>
      have hge1 : (1 : ℚ) ≤ (fun x : ℚ ↦ x ^ d + 1)^[k + 1] 0 := by
        rw [Function.iterate_succ_apply']
        have hk := hge0 k
        have : (0 : ℚ) ≤ ((fun x : ℚ ↦ x ^ d + 1)^[k] 0) ^ d := by positivity
        linarith
      have hpow : (fun x : ℚ ↦ x ^ d + 1)^[k + 1] 0 ≤
          ((fun x : ℚ ↦ x ^ d + 1)^[k + 1] 0) ^ d := by
        simpa [pow_one] using pow_le_pow_right₀ hge1 hd
      linarith
  exact (strictMono_nat_of_lt_succ hstep).injective

/-- **Non-wandering sharpness witness ($c = 0$)**: over any field $K$ and $d \ge 1$, the critical
point $0$ is fixed by $x \mapsto x^d + 0$, hence is not wandering. -/
theorem not_injective_iterate_X_pow_zero {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d) :
    ¬ Function.Injective (fun m : ℕ ↦ (fun x : K ↦ x ^ d + 0)^[m] 0) := fun hinj ↦ by
  have h01 : (fun x : K ↦ x ^ d + 0)^[1] 0 = (fun x : K ↦ x ^ d + 0)^[0] 0 := by
    simp [zero_pow (by omega : d ≠ 0)]
  exact one_ne_zero (hinj h01)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Kummer-independence sharpness witness when the wandering hypothesis fails**: for
$f(X) = X^2 \in \mathbb{F}_5[X]$ ($c = 0$, $(2 : \mathbb{F}_5) \ne 0$, $0$ fixed rather than
wandering), at level $n = 1$ inside $\overline{\mathbb{F}_5(t)}$ with $\xi = -1$, the product
$\prod_{w \in f^{-1}(t)} w^1 = -t = (2 w_0)^2$ is a square in $E_1^\times$, even though $2 \nmid 1$.
-/
theorem not_unicritical_kummer_independence_X_sq_zmod5 :
    let E := AlgebraicClosure (RatFunc (ZMod 5))
    ∃ (ξ : E) (_ : IsPrimitiveRoot ξ 2)
      (e : (iteratedPreimagePoly 2 (X ^ 2 + C (0 : ZMod 5)) 1 1
        (RatFunc.X : RatFunc (ZMod 5))).rootSet E → ℤ),
      (∃ u : (IntermediateField.adjoin (RatFunc (ZMod 5))⟮ξ⟯
          ((iteratedPreimagePoly 2 (X ^ 2 + C (0 : ZMod 5)) 1 1
            (RatFunc.X : RatFunc (ZMod 5))).rootSet E))ˣ,
        (∏ w : (iteratedPreimagePoly 2 (X ^ 2 + C (0 : ZMod 5)) 1 1
          (RatFunc.X : RatFunc (ZMod 5))).rootSet E,
          ((w : E) - algebraMap (ZMod 5) E 0) ^ (e w)) = ((u : _) : E) ^ 2) ∧
      ∃ w, ¬ (2 : ℤ) ∣ e w := by
  classical
  intro E
  have hd5 : ((2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have h2E : (2 : E) ≠ 0 := by
    rw [show (2 : E) = algebraMap (ZMod 5) E 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ (algebraMap (ZMod 5) E).injective).mpr (by decide)
  have hξ : IsPrimitiveRoot (-1 : E) 2 := by
    refine IsPrimitiveRoot.iff_def (-1 : E) 2 |>.mpr ⟨by ring, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hodd : l % 2 = 1 := by omega
    have hpow : (-1 : E) ^ l = -1 := by
      rw [← Nat.div_add_mod l 2, pow_add, pow_mul, show (-1 : E) ^ 2 = 1 by ring, one_pow,
        one_mul, hodd, pow_one]
    rw [hpow] at hl
    have h20 : (2 : E) = 0 := by
      have : (1 : E) + 1 = 0 := by linear_combination -hl
      simpa [one_add_one_eq_two] using this
    exact h2E h20
  set F1 := iteratedPreimagePoly 2 (X ^ 2 + C (0 : ZMod 5)) 1 1 (RatFunc.X : RatFunc (ZMod 5))
  have hF1_eq : F1 = X ^ 2 - C (RatFunc.X : RatFunc (ZMod 5)) := by
    dsimp only [F1]
    rw [iteratedPreimagePoly_one_X_pow_add_C (by decide) (0 : ZMod 5)]; simp
  have hsplit : (F1.map (algebraMap (RatFunc (ZMod 5)) E)).Splits := IsAlgClosed.splits _
  have ht := RatFunc.transcendental_X (K := ZMod 5)
  have hcard : Nat.card (F1.rootSet E) = 2 := by
    simpa [F1] using card_rootSet_iteratedPreimagePoly_X_pow_add_C (by decide) hd5 (0 : ZMod 5) 1 ht
      hsplit
  have hne : Nonempty (F1.rootSet E) := (Nat.card_pos_iff.mp (by rw [hcard]; decide)).1
  obtain ⟨w₀⟩ := hne
  have hw₀_sq : (w₀ : E) ^ 2 = algebraMap (RatFunc (ZMod 5)) E (RatFunc.X : RatFunc (ZMod 5)) := by
    have h0 : (aeval (w₀ : E)) (X ^ 2 - C (RatFunc.X : RatFunc (ZMod 5))) = 0 := by
      rw [← hF1_eq]; exact aeval_eq_zero_of_mem_rootSet w₀.2
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
    exact h0
  have hw₀_ne : (w₀ : E) ≠ 0 := fun h0 ↦
    sub_algebraMap_ne_zero_of_transcendental ht (0 : ZMod 5) (by
      apply (algebraMap (RatFunc (ZMod 5)) E).injective
      simp [← hw₀_sq, h0])
  have hneg_mem : -(w₀ : E) ∈ F1.rootSet E := by
    rw [mem_rootSet_of_ne (by rw [hF1_eq]; exact X_pow_sub_C_ne_zero (by decide) _)]
    have hneg : (aeval (-(w₀ : E))) (X ^ 2 - C (RatFunc.X : RatFunc (ZMod 5))) = 0 := by
      rw [map_sub, map_pow, aeval_X, aeval_C, neg_sq, hw₀_sq, sub_self]
    rw [← hF1_eq] at hneg
    exact hneg
  let w₁ : F1.rootSet E := ⟨-(w₀ : E), hneg_mem⟩
  have hw₀_ne_w₁ : w₀ ≠ w₁ := fun heq ↦ by
    have hval : (w₀ : E) = -(w₀ : E) := congrArg Subtype.val heq
    have h2w : (2 : E) * (w₀ : E) = 0 := by linear_combination hval
    exact (mul_eq_zero.mp h2w).elim h2E hw₀_ne
  have huniv : (Finset.univ : Finset (F1.rootSet E)) = {w₀, w₁} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hw₀_ne_w₁, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  refine ⟨-1, hξ, fun _ ↦ 1, ?_, w₀, by norm_num⟩
  set E1 := IntermediateField.adjoin (RatFunc (ZMod 5))⟮(-1 : E)⟯ (F1.rootSet E)
  have h2_mem : (2 : E) ∈ E1 := by
    have h2_eq : (2 : E) = algebraMap (RatFunc (ZMod 5))⟮(-1 : E)⟯ E 2 := (map_ofNat _ 2).symm
    rw [h2_eq]
    exact E1.algebraMap_mem 2
  have hu_mem : (2 : E) * (w₀ : E) ∈ E1 :=
    mul_mem h2_mem (IntermediateField.subset_adjoin _ _ w₀.2)
  have hu_ne : (⟨(2 : E) * (w₀ : E), hu_mem⟩ : E1) ≠ 0 := fun h0 ↦ by
    have hval : (2 : E) * (w₀ : E) = 0 := congrArg Subtype.val h0
    exact (mul_eq_zero.mp hval).elim h2E hw₀_ne
  refine ⟨Units.mk0 ⟨(2 : E) * (w₀ : E), hu_mem⟩ hu_ne, ?_⟩
  have hcases : ∀ w : F1.rootSet E, w = w₀ ∨ w = w₁ := fun w ↦ by
    have hw : w ∈ ({w₀, w₁} : Finset (F1.rootSet E)) := huniv ▸ Finset.mem_univ w
    simpa using hw
  dsimp only [F1] at w₀ w₁ hcases
  rw [Fintype.prod_eq_mul w₀ w₁ hw₀_ne_w₁ (fun w hw ↦ by exfalso; exact (hcases w).elim hw.1 hw.2)]
  have hfour : (4 : E) = -1 := by
    have h5 : ((5 : ℕ) : E) = 0 := by
      rw [show ((5 : ℕ) : E) = algebraMap (ZMod 5) E ((5 : ℕ) : ZMod 5) from
        (map_natCast _ 5).symm]
      have : ((5 : ℕ) : ZMod 5) = 0 := by decide
      rw [this, map_zero]
    have : (4 : E) + 1 = 0 := by rw [← h5]; norm_num
    linear_combination this
  simp only [map_zero, sub_zero, zpow_one, Units.val_mk0]
  change (w₀ : E) * -(w₀ : E) = ((2 : E) * (w₀ : E)) ^ 2
  calc (w₀ : E) * -(w₀ : E) = -1 * (w₀ : E) ^ 2 := by ring
    _ = (4 : E) * (w₀ : E) ^ 2 := by rw [hfour]
    _ = ((2 : E) * (w₀ : E)) ^ 2 := by ring

end Witnesses

end Polynomial
