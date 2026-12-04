/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.InfinitesimalHodgeTateCrystalline.LabeledNewtonHodge
import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Crystalline Ordinarity Equivalence for Labeled Filtered $(\varphi, N)$-Modules

Under standard Lean axioms, this module develops:
1. Graded-dimension additivity (`zGradedDim_eq_add_of_exact`) and complete-flag characteristic
   polynomial splitting (`splits_linearizedFrobenius_of_completeFlag`).
2. `HasWeaklyAdmissibleFlag`, `HasWeaklyAdmissibleFlagWithHodgeJumps`, and
   `IsOrdinaryLabeledFilteredPhiModule`, plus `isWeaklyAdmissible_subobject_of_totalEndpoints_eq`.
3. Sharp $f \ge 1$ Hida--Geraghty ordinarity equivalence
   (`hasWeaklyAdmissibleFlagWithHodgeJumps_iff_isOrdinary_of_strictMono`) for strictly monotone
   averaged Hodge slopes.
4. Unconditional $f = 1$ ordinarity equivalence
   (`hasWeaklyAdmissibleFlag_monotone_iff_isOrdinary_of_unramified`) over an unramified base.

## Main declarations

* `PaperLib.PadicHodge.zGradedDim_eq_add_of_exact`,
  `PaperLib.PadicHodge.isWeaklyAdmissible_subobject_of_totalEndpoints_eq`,
  `PaperLib.PadicHodge.splits_linearizedFrobenius_of_completeFlag`.
* `PaperLib.PadicHodge.HasWeaklyAdmissibleFlag`,
  `PaperLib.PadicHodge.HasWeaklyAdmissibleFlagWithHodgeJumps`,
  `PaperLib.PadicHodge.IsOrdinaryLabeledFilteredPhiModule`.
* `PaperLib.PadicHodge.hasWeaklyAdmissibleFlagWithHodgeJumps_iff_isOrdinary_of_strictMono`,
  `PaperLib.PadicHodge.hasWeaklyAdmissibleFlag_monotone_iff_isOrdinary_of_unramified`.

## References

* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*,
  Astérisque 223 (1994), 321–347.
* H. Hida, *Galois representations into $\mathrm{GL}_2(\mathbb{Z}_p[[X]])$ attached to ordinary
  cusp forms*, Invent. Math. 85 (1986), 545–613.
* D. Geraghty, *Modularity lifting theorems for ordinary Galois representations*,
  Math. Ann. 373 (2019), 1341–1427.

## Formalization notes

* All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
open scoped TensorProduct
namespace PaperLib.PadicHodge
open PaperLib.FilteredPhiNModule (LabeledFilteredPhiModule)
open Submodule hiding map_top sum_mem mk_eq_zero
open LinearMap (baseChange_id charpoly_toMatrix det_toMatrix toMatrix_apply)
open Module (finrank finrank_baseChange finBasis)
open Finset (sum_le_sum mem_univ sum_congr)
open Function (Injective Exact Surjective)
open TauCeti (prefixSum prefixSum_zero prefixSum_succ prefixSum_eq_sum_castLE)

private abbrev AVZ (K₀ : Type*) [DivisionRing K₀] := AddValuation K₀ (WithTop ℤ)

/-! ### 1. Graded-Dimension Additivity, Flag Splitting, and Ordinarity Equivalence -/
section OrdinarityTheory

private lemma eq_monotone_of_card_eq {n : ℕ} {f g : Fin n → ℤ} (hf : Monotone f) (hg : Monotone g)
    (hc : ∀ i, (Finset.univ.filter fun s : Fin n ↦ f s = i).card =
      (Finset.univ.filter fun s : Fin n ↦ g s = i).card) : f = g :=
  List.ofFn_injective <| (Multiset.coe_eq_coe.mp (Multiset.ext.mpr fun i ↦ by
    have c (u : Fin n → ℤ) : Multiset.count i (List.ofFn u : Multiset ℤ) =
        (Finset.univ.filter fun s : Fin n ↦ u s = i).card := by
      rw [← Fin.univ_val_map, Multiset.count_map]
      simp [eq_comm, Finset.card, Finset.filter_val]
    rw [c, c, hc i])).eq_of_pairwise'
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hf h.le)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hg h.le)

private lemma sum_fin_eq {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α)
    (g : Fin n → α) (hfg : ∀ i : Fin m, f i = g (i.cast h)) : ∑ i, f i = ∑ j, g j := by
  subst h; exact sum_congr rfl fun i _ ↦ hfg i

private lemma ivP {K₀ : Type*} [Field K₀] (v : AVZ K₀) (s : Multiset K₀)
    (hs : ∀ x ∈ s, x ≠ 0) : v.intVal s.prod = (s.map v.intVal).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [v.intVal_one]
  | cons a t ih =>
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      v.intVal_mul_of_ne_zero (hs a (Multiset.mem_cons_self a t))
        (Multiset.prod_ne_zero fun h0 ↦ ht 0 h0 rfl), ih ht]

private lemma cp0 {K₀ V : Type*} [Field K₀] [AddCommGroup V] [Module K₀ V] [FiniteDimensional K₀ V]
    (T : V →ₗ[K₀] V) : T.charpoly.coeff 0 = (-1) ^ finrank K₀ V * T.det := by
  have hd := Matrix.det_eq_sign_charpoly_coeff
    (LinearMap.toMatrix (finBasis K₀ V) (finBasis K₀ V) T)
  rw [det_toMatrix, charpoly_toMatrix, Fintype.card_fin] at hd
  rw [hd, ← mul_assoc, ← sq, ← pow_mul, mul_comm _ 2, pow_mul]; simp

private lemma cp0N {K₀ D : Type*} [Field K₀] [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (Φ : D ≃ₗ[K₀] D) : Φ.toLinearMap.charpoly.coeff 0 ≠ 0 :=
  cp0 Φ.toLinearMap ▸ mul_ne_zero (pow_ne_zero _ (by norm_num))
    (by rw [← LinearEquiv.coe_det]; exact Units.ne_zero _)

private lemma rN0 {K₀ D : Type*} [Field K₀] [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    {Φ : D ≃ₗ[K₀] D} {α : K₀} (h : α ∈ Φ.toLinearMap.charpoly.roots) : α ≠ 0 :=
  fun h0 ↦ cp0N Φ <| by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.IsRoot, ← h0]
    exact (Polynomial.mem_roots Φ.toLinearMap.charpoly_monic.ne_zero).mp h

private lemma tkF {α : Type*} (l : List α) (p : α → Bool) : ∀ k (hk : k ≤ l.length),
    (∀ i (hi : i < k), p (l[i]'(hi.trans_le hk)) = true) →
    (∀ i (hi : i < l.length), k ≤ i → p (l[i]'hi) = false) → l.take k = l.filter p
  | 0, _, _, h2 => (List.filter_eq_nil_iff.mpr fun _ h ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      exact Bool.eq_false_iff.mp (h2 i hi (Nat.zero_le _))).symm
  | k + 1, hk, h1, h2 => by
      cases l with
      | nil => simp at hk
      | cons x xs =>
        have hx : p x = true := h1 0 (Nat.zero_lt_succ _)
        rw [List.take_succ_cons, List.filter_cons]; simp only [hx, ↓reduceIte]
        exact congrArg (x :: ·) (tkF xs p k (Nat.succ_le_succ_iff.mp hk) (fun i hi ↦ h1 (i + 1)
          (Nat.succ_lt_succ hi)) fun i hi hki ↦ h2 (i + 1) (Nat.succ_lt_succ hi) (by omega))

/-- Graded dimensions are additive on exact sequences `W₁ → W → W₂` with `ι` injective. -/
theorem zGradedDim_eq_add_of_exact {K W₁ W W₂ : Type*} [Field K] [AddCommGroup W₁] [Module K W₁]
    [FiniteDimensional K W₁] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂] {ι : W₁ →ₗ[K] W} {π : W →ₗ[K] W₂}
    (hι : Injective ι) (hex : Exact ι π) {F : ℤ → Submodule K W}
    (hF : IsExhaustiveSeparatedDecreasing F) (i : ℤ) :
    zGradedDim F i =
      zGradedDim (pullbackZFiltration ι F) i + zGradedDim (pushforwardZFiltration π F) i := by
  have hfin (j : ℤ) :
      finrank K (F j) =
        finrank K (pullbackZFiltration ι F j) + finrank K (pushforwardZFiltration π F j) := by
    let p' : F j →ₗ[K] pushforwardZFiltration π F j :=
      (π.comp (F j).subtype).codRestrict _ fun ⟨x, hx⟩ ↦ ⟨x, hx, rfl⟩
    let i' : pullbackZFiltration ι F j →ₗ[K] F j :=
      (ι.comp (pullbackZFiltration ι F j).subtype).codRestrict _ fun ⟨_, hx⟩ ↦ hx
    have hp'_surj : Surjective p' := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    have hi'_inj : Injective i' := fun _ _ h ↦ Subtype.ext (hι (congrArg Subtype.val h))
    have hker : LinearMap.ker p' = LinearMap.range i' := by
      ext ⟨x, hx⟩; constructor
      · intro h0
        have hx0 : π x = 0 := congrArg Subtype.val h0
        obtain ⟨y, rfl⟩ := (hex x).mp hx0
        exact ⟨⟨y, hx⟩, rfl⟩
      · rintro ⟨⟨y, _⟩, hy⟩
        apply Subtype.ext
        have hval : ι y = x := congrArg Subtype.val hy
        change π x = 0
        rw [← hval]
        exact (hex (ι y)).mpr ⟨y, rfl⟩
    have hr := LinearMap.finrank_range_add_finrank_ker p'
    rw [LinearMap.range_eq_top.mpr hp'_surj, finrank_top, hker,
      ← (LinearEquiv.ofInjective i' hi'_inj).finrank_eq] at hr
    omega
  have h1 := hF.antitone (by omega : i ≤ i + 1)
  have h2 := (hF.pullback_of_injective hι).antitone (by omega : i ≤ i + 1)
  have h3 : (pushforwardZFiltration π F) (i + 1) ≤ (pushforwardZFiltration π F) i :=
    Submodule.map_mono h1
  have hz1 := zGradedDim_eq_sub h1
  have hz2 := zGradedDim_eq_sub h2
  have hz3 := zGradedDim_eq_sub h3
  have hle1 := Submodule.finrank_mono h1
  have hle2 := Submodule.finrank_mono h2
  have hle3 := Submodule.finrank_mono h3
  have ha := hfin i
  have hb := hfin (i + 1)
  omega

private lemma finrank_flag_step {K₀ D : Type*} [Field K₀] [AddCommGroup D] [Module K₀ D]
    {n : ℕ} (U : Fin (n + 1) → Submodule K₀ D) (h0 : U 0 = ⊥)
    (hstep : ∀ j : Fin n, finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1) :
    ∀ k : Fin (n + 1), finrank K₀ (U k) = k.1 := by
  have hrec : ∀ m (hm : m < n + 1), finrank K₀ (U ⟨m, hm⟩) = m :=
    Nat.rec (fun _ ↦ by change finrank K₀ ↥(U 0) = 0; rw [h0, finrank_bot])
      fun m ih hm ↦ by
        have hm' : m < n := Nat.lt_of_succ_lt_succ hm
        simpa [ih (Nat.lt_succ_of_lt hm')] using hstep ⟨m, hm'⟩
  intro k
  exact hrec k.1 k.2

/-- Subobject of a weakly admissible module with equal endpoints is weakly admissible. -/
theorem isWeaklyAdmissible_subobject_of_totalEndpoints_eq {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L]
    [Fintype (K₀ →ₐ[E] L)] {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    {M : LabeledFilteredPhiModule p K₀ σ E L D} {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) (hWA : M.IsWeaklyAdmissible v)
    {D' : Submodule K₀ D} (hD' : M.IsPhiNStable D')
    (heq : (M.subobject D' hD').totalHodgeEndpoint = (M.subobject D' hD').totalNewtonEndpoint v) :
    (M.subobject D' hD').IsWeaklyAdmissible v := by
  rw [LabeledFilteredPhiModule.isWeaklyAdmissible_iff]
  refine ⟨heq, fun W hW ↦ ?_⟩
  let W' := W.map D'.subtype
  have hW' : M.IsPhiNStable W' := by
    rw [LabeledFilteredPhiModule.isPhiNStable_iff]
    have hW_st := LabeledFilteredPhiModule.isPhiNStable_iff.mp hW
    refine ⟨?_, ?_⟩ <;> rintro _ ⟨x, hx, rfl⟩
    · refine ⟨(M.subobject D' hD').frobenius x, hW_st.1 x hx, ?_⟩
      change (((M.subobject D' hD').frobenius x : ↥D') : D) = M.frobenius (x : D)
      exact M.coe_subobject_frobenius D' hD' x
    · refine ⟨(M.subobject D' hD').monodromy x, hW_st.2 x hx, ?_⟩
      change (((M.subobject D' hD').monodromy x : ↥D') : D) = M.monodromy (x : D)
      exact M.coe_subobject_monodromy D' hD' x
  let e : ↥W ≃ₗ[K₀] ↥W' := equivMapOfInjective D'.subtype D'.injective_subtype W
  have hN : (M.subobject W' hW').frobenius.newtonEndpoint v =
      ((M.subobject D' hD').subobject W hW).frobenius.newtonEndpoint v :=
    PaperLib.FilteredPhiNModule.newtonEndpoint_eq_of_equiv hv e _ _ fun x ↦ Subtype.ext (by
      change ((M.subobject W' hW').frobenius (e x) : D) =
        ((((((M.subobject D' hD').subobject W hW).frobenius x) : ↥W) : ↥D') : D)
      rw [M.coe_subobject_frobenius, LabeledFilteredPhiModule.coe_subobject_frobenius,
        M.coe_subobject_frobenius]
      rfl)
  have hH : (M.subobject W' hW').totalHodgeEndpoint =
      ((M.subobject D' hD').subobject W hW).totalHodgeEndpoint := by
    rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def,
      LabeledFilteredPhiModule.totalHodgeEndpoint_def]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [LabeledFilteredPhiModule.subobject_filTau, LabeledFilteredPhiModule.subobject_filTau,
      LabeledFilteredPhiModule.subobject_filTau]
    rw [← hodgeEndpoint_pullback_linearEquiv (e.baseChange K₀ (TauScalar τ.toRingHom) _ _)]
    congr 1; funext i
    rw [pullbackZFiltration_apply, pullbackZFiltration_apply, pullbackZFiltration_apply,
      pullbackZFiltration_apply, ← Submodule.comap_comp, ← Submodule.comap_comp]
    change Submodule.comap ((W'.subtype.baseChange _) ∘ₗ (e.toLinearMap.baseChange _))
        (M.filTau τ i) =
      Submodule.comap ((D'.subtype.baseChange _) ∘ₗ (W.subtype.baseChange _)) (M.filTau τ i)
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    rfl
  rw [← hH, LabeledFilteredPhiModule.totalNewtonEndpoint_def, ← hN,
    ← LabeledFilteredPhiModule.totalNewtonEndpoint_def]
  exact (LabeledFilteredPhiModule.isWeaklyAdmissible_iff.mp hWA).2 W' hW'

private lemma splits_and_roots_le_of_invariant {K₀ D : Type*} [Field K₀] [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] {T : D →ₗ[K₀] D} (hs : T.charpoly.Splits)
    {W : Submodule K₀ D} (hW : ∀ x ∈ W, T x ∈ W) :
    (T.restrict hW).charpoly.Splits ∧ (T.restrict hW).charpoly.roots ≤ T.charpoly.roots := by
  let TW := T.restrict hW
  let TQ := W.mapQ W T (fun _ hx ↦ hW _ hx)
  have hcomm1 : T ∘ₗ W.subtype = W.subtype ∘ₗ TW := LinearMap.ext fun _ ↦ rfl
  have hcomm2 : TQ ∘ₗ W.mkQ = W.mkQ ∘ₗ T := LinearMap.ext fun _ ↦ rfl
  have hex : Exact W.subtype W.mkQ := fun x ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hmul : T.charpoly = TW.charpoly * TQ.charpoly :=
    LinearMap.charpoly_eq_mul_of_exact W.injective_subtype W.mkQ_surjective hex hcomm1 hcomm2
  have hdvd : TW.charpoly ∣ T.charpoly := hmul ▸ dvd_mul_right _ _
  have hsp : TW.charpoly.Splits := hs.of_dvd T.charpoly_monic.ne_zero hdvd
  have hne : TW.charpoly * TQ.charpoly ≠ 0 := hmul ▸ T.charpoly_monic.ne_zero
  rw [hmul, Polynomial.roots_mul hne]
  exact ⟨hsp, le_self_add⟩

private lemma prefixSum_sort_le_submultiset {n k : ℕ} (hk : k ≤ n) (s l : Multiset ℚ)
    (hsl : s ≤ l) (hcard_s : s.card = k) (hcard_l : l.card = n) :
    prefixSum k (fun r : Fin n ↦
      (l.sort (· ≤ ·))[r.1]'(by rw [Multiset.length_sort, hcard_l]; exact r.2)) ≤ s.sum := by
  let ls := l.sort (· ≤ ·)
  let ss := s.sort (· ≤ ·)
  have hlen_l : ls.length = n := by rw [Multiset.length_sort, hcard_l]
  have hlen_s : ss.length = k := by rw [Multiset.length_sort, hcard_s]
  let ν : Fin n → ℚ := fun r ↦ ls[r.1]'(hlen_l ▸ r.2)
  let μ : Fin k → ℚ := fun r ↦ ss[r.1]'(hlen_s ▸ r.2)
  have hν_mono : Monotone ν := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    exact List.pairwise_iff_get.mp (Multiset.pairwise_sort l (· ≤ ·))
      ⟨i.1, hlen_l.symm ▸ i.2⟩ ⟨j.1, hlen_l.symm ▸ j.2⟩ hlt
  have hμ_mono : Monotone μ := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    exact List.pairwise_iff_get.mp (Multiset.pairwise_sort s (· ≤ ·))
      ⟨i.1, hlen_s.symm ▸ i.2⟩ ⟨j.1, hlen_s.symm ▸ j.2⟩ hlt
  have hle_pt (r : Fin k) : ν (Fin.castLE hk r) ≤ μ r := by
    let a := μ r
    have hc1 : r.1 + 1 ≤ (Finset.univ.filter fun i : Fin k ↦ μ i ≤ a).card := by
      have : Finset.Iic r ⊆ Finset.univ.filter (fun i : Fin k ↦ μ i ≤ a) := fun i hi ↦
        Finset.mem_filter.mpr ⟨mem_univ i, hμ_mono (Finset.mem_Iic.mp hi)⟩
      have hcard := Finset.card_le_card this
      rw [Fin.card_Iic] at hcard
      exact hcard
    have hc_eq (u : Multiset ℚ) {m : ℕ} (hl : (u.sort (· ≤ ·)).length = m) :
        (Finset.univ.filter fun i : Fin m ↦ (u.sort (· ≤ ·))[i.1]'(hl ▸ i.2) ≤ a).card =
          Multiset.countP (· ≤ a) u := by
      have hs_u : (u.sort (· ≤ ·) : Multiset ℚ) = u := Multiset.sort_eq u (· ≤ ·)
      conv_rhs => rw [← hs_u]
      have h1 : (u.sort (· ≤ ·) : Multiset ℚ) =
          (List.ofFn fun i : Fin m ↦ (u.sort (· ≤ ·))[i.1]'(hl ▸ i.2) : Multiset ℚ) := by
        congr 1; exact List.ext_getElem (by simp [hl]) fun i hi _ ↦ by simp
      rw [h1, ← Fin.univ_val_map]
      simp [Finset.card, Finset.filter_val]
    have hc_mono : Multiset.countP (· ≤ a) s ≤ Multiset.countP (· ≤ a) l := by
      obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp hsl
      simp [Multiset.countP_add]
    have h2 : r.1 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ ν i ≤ a).card := by
      calc r.1 + 1 ≤ (Finset.univ.filter fun i : Fin k ↦ μ i ≤ a).card := hc1
        _ = Multiset.countP (· ≤ a) s := hc_eq s hlen_s
        _ ≤ Multiset.countP (· ≤ a) l := hc_mono
        _ = (Finset.univ.filter fun i : Fin n ↦ ν i ≤ a).card := (hc_eq l hlen_l).symm
    by_contra hgt
    push Not at hgt
    have hsub : Finset.univ.filter (fun i : Fin n ↦ ν i ≤ a) ⊆
        Finset.univ.filter (fun i : Fin n ↦ i.1 < r.1) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨mem_univ i, ?_⟩
      by_contra hge
      push Not at hge
      exact absurd (hν_mono (Fin.mk_le_mk.mpr hge)) (not_le.mpr (lt_of_le_of_lt hi.2 hgt))
    have hcard' := Finset.card_le_card hsub
    have hfin : (Finset.univ.filter fun i : Fin n ↦ i.1 < r.1).card = r.1 := by
      calc (Finset.univ.filter fun i : Fin n ↦ i.1 < r.1).card
          = (Finset.image (Fin.castLE hk) (Finset.Iio ⟨r.1, r.2⟩)).card := by
              congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_Iio, Fin.ext_iff]
              exact ⟨fun h ↦ ⟨⟨i.1, lt_of_lt_of_le h (Nat.le_of_lt r.2)⟩, h, rfl⟩,
                fun ⟨j, hj, hij⟩ ↦ hij ▸ hj⟩
        _ = (Finset.Iio (⟨r.1, r.2⟩ : Fin k)).card :=
              Finset.card_image_of_injective _ (Fin.castLE_injective hk)
        _ = r.1 := Fin.card_Iio _
    omega
  rw [prefixSum_eq_sum_castLE hk]
  have hs_sum : s.sum = ∑ r : Fin k, μ r := by
    rw [← Multiset.sort_eq s (· ≤ ·), Multiset.sum_coe, ← List.sum_ofFn]
    have : List.ofFn μ = ss := List.ext_getElem (by simp [hlen_s]) fun i hi _ ↦ by simp [μ]
    rw [this]
  rw [hs_sum]
  exact sum_le_sum fun r _ ↦ hle_pt r

/-- A complete `(\varphi, N)`-stable flag whose subobjects are weakly admissible. -/
def HasWeaklyAdmissibleFlag {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (v : AddValuation K₀ (WithTop ℤ)) : Prop :=
  ∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)),
    U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
      (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
      (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1)

/-- Unfolded definition of `HasWeaklyAdmissibleFlag`. -/
theorem hasWeaklyAdmissibleFlag_def {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (v : AddValuation K₀ (WithTop ℤ)) :
    HasWeaklyAdmissibleFlag M v =
      (∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)),
        U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
          (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
          (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1)) := by
  rw [HasWeaklyAdmissibleFlag]

/-- Equivalence characterization of `HasWeaklyAdmissibleFlag`. -/
@[grind =]
theorem hasWeaklyAdmissibleFlag_iff {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    {M : LabeledFilteredPhiModule p K₀ σ E L D} {v : AddValuation K₀ (WithTop ℤ)} :
    HasWeaklyAdmissibleFlag M v ↔
      ∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)),
        U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
          (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
          (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1) :=
  Iff.rfl

/-- A complete weakly admissible flag realizing minimal ascending Hodge jumps at every `τ`. -/
def HasWeaklyAdmissibleFlagWithHodgeJumps {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (v : AddValuation K₀ (WithTop ℤ)) : Prop :=
  ∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)),
    U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
      (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
      (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1) ∧
      (∀ (τ : K₀ →ₐ[E] L) (j : Fin (finrank K₀ D + 1)),
        hodgeEndpoint ((M.subobject (U j) (hU j)).filTau τ) =
          ∑ r : Fin (finrank K₀ (U j)), M.hodgeSlopesAtTau τ ⟨r.1,
            lt_of_lt_of_le r.2 (finrank_le _)⟩)

/-- Unfolded definition of `HasWeaklyAdmissibleFlagWithHodgeJumps`. -/
theorem hasWeaklyAdmissibleFlagWithHodgeJumps_def {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (v : AddValuation K₀ (WithTop ℤ)) :
    HasWeaklyAdmissibleFlagWithHodgeJumps M v =
      (∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)),
        U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
          (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
          (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1) ∧
          (∀ (τ : K₀ →ₐ[E] L) (j : Fin (finrank K₀ D + 1)),
            hodgeEndpoint ((M.subobject (U j) (hU j)).filTau τ) =
              ∑ r : Fin (finrank K₀ (U j)),
                M.hodgeSlopesAtTau τ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩)) := by
  rw [HasWeaklyAdmissibleFlagWithHodgeJumps]

/-- Equivalence characterization of `HasWeaklyAdmissibleFlagWithHodgeJumps`. -/
@[grind =]
theorem hasWeaklyAdmissibleFlagWithHodgeJumps_iff {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    {M : LabeledFilteredPhiModule p K₀ σ E L D} {v : AddValuation K₀ (WithTop ℤ)} :
    HasWeaklyAdmissibleFlagWithHodgeJumps M v ↔
      ∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)),
        U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
          (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
          (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1) ∧
          (∀ (τ : K₀ →ₐ[E] L) (j : Fin (finrank K₀ D + 1)),
            hodgeEndpoint ((M.subobject (U j) (hU j)).filTau τ) =
              ∑ r : Fin (finrank K₀ (U j)),
                M.hodgeSlopesAtTau τ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩) :=
  Iff.rfl

/-- Ordinarity of a split labeled module: averaged Hodge slopes equal linearized Newton slopes. -/
def IsOrdinaryLabeledFilteredPhiModule {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (f : ℕ) (hσ : σ ^ f = 1)
    (v : AddValuation K₀ (WithTop ℤ))
    (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits) : Prop :=
  ∀ r : Fin (finrank K₀ D), M.avgHodgeSlopes r = M.linearizedNewtonSlopes f hσ v hsplit r

/-- Unfolded definition of `IsOrdinaryLabeledFilteredPhiModule`. -/
theorem isOrdinaryLabeledFilteredPhiModule_def {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ σ E L D) (f : ℕ) (hσ : σ ^ f = 1)
    (v : AddValuation K₀ (WithTop ℤ))
    (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits) :
    IsOrdinaryLabeledFilteredPhiModule M f hσ v hsplit =
      (∀ r : Fin (finrank K₀ D), M.avgHodgeSlopes r =
        M.linearizedNewtonSlopes f hσ v hsplit r) := by
  rw [IsOrdinaryLabeledFilteredPhiModule]

/-- Equivalence characterization of `IsOrdinaryLabeledFilteredPhiModule`. -/
@[grind =]
theorem isOrdinaryLabeledFilteredPhiModule_iff {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    {M : LabeledFilteredPhiModule p K₀ σ E L D} {f : ℕ} {hσ : σ ^ f = 1}
    {v : AddValuation K₀ (WithTop ℤ)}
    {hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits} :
    IsOrdinaryLabeledFilteredPhiModule M f hσ v hsplit ↔
      ∀ r : Fin (finrank K₀ D), M.avgHodgeSlopes r = M.linearizedNewtonSlopes f hσ v hsplit r :=
  Iff.rfl

private lemma semilinearPow_mem_of_stable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {D : Type*} [AddCommGroup D]
    [Module K₀ D] (M : LabeledFilteredPhiModule p K₀ σ E L D) {W : Submodule K₀ D}
    (hW : M.IsPhiNStable W) (f : ℕ) (hσ : σ ^ f = 1) :
    ∀ x ∈ W, (M.linearizedFrobenius f hσ).toLinearMap x ∈ W := by
  intro x hx
  have hrec : ∀ k, M.semilinearPow k x ∈ W :=
    Nat.rec (by rw [M.semilinearPow_zero]; exact hx) fun k ih ↦ by
      rw [M.semilinearPow_succ]
      exact (LabeledFilteredPhiModule.isPhiNStable_iff.mp hW).1 _ ih
  rw [LinearEquiv.coe_toLinearMap, M.linearizedFrobenius_apply]
  exact hrec f

private lemma charpoly_subobject_linFrob {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : LabeledFilteredPhiModule p K₀ σ E L D)
    (f : ℕ) (hσ : σ ^ f = 1) (W : Submodule K₀ D) (hW : M.IsPhiNStable W) :
    ((M.subobject W hW).linearizedFrobenius f hσ).toLinearMap.charpoly =
      ((M.linearizedFrobenius f hσ).toLinearMap.restrict
        (semilinearPow_mem_of_stable M hW f hσ)).charpoly := by
  congr 1; ext ⟨x, hx⟩
  exact M.coe_subobject_linearizedFrobenius W hW f hσ ⟨x, hx⟩

/-- Forward Hida--Geraghty ordinarity: a complete minimal-jump flag forces ordinarity. -/
theorem isOrdinaryLabeledFilteredPhiModule_of_hasWeaklyAdmissibleFlagWithHodgeJumps
    {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L]
    [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : LabeledFilteredPhiModule p K₀ σ E L D)
    (f : ℕ) (hf : 0 < f) (hσ : σ ^ f = 1) (hcard : Fintype.card (K₀ →ₐ[E] L) = f)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hvp : 0 ≤ v (p : K₀)) (hWA : M.IsWeaklyAdmissible v)
    (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits)
    (hflag : HasWeaklyAdmissibleFlagWithHodgeJumps M v) :
    IsOrdinaryLabeledFilteredPhiModule M f hσ v hsplit := by
  obtain ⟨U, hU, h0, _, _, hU_wa, hstep, hmin⟩ := hflag
  have hdim := finrank_flag_step U h0 hstep
  have hf0 : (0 : ℚ) < f := Nat.cast_pos.mpr hf
  let Φ₀ := (M.linearizedFrobenius f hσ).toLinearMap
  let ν := M.linearizedNewtonSlopes f hσ v hsplit
  have hpre (k : Fin (finrank K₀ D + 1)) : prefixSum k.1 M.avgHodgeSlopes = prefixSum k.1 ν := by
    have havg : prefixSum k.1 M.avgHodgeSlopes =
        ((M.subobject (U k) (hU k)).frobenius.newtonEndpoint v : ℚ) := by
      have hwa_k := (LabeledFilteredPhiModule.isWeaklyAdmissible_iff.mp (hU_wa k)).1
      rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def,
        LabeledFilteredPhiModule.totalNewtonEndpoint_def, hcard] at hwa_k
      have hsum_h : ((M.subobject (U k) (hU k)).totalHodgeEndpoint : ℚ) / f =
          prefixSum k.1 M.avgHodgeSlopes := by
        rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def]
        have hcongr : ∑ τ : K₀ →ₐ[E] L, hodgeEndpoint ((M.subobject (U k) (hU k)).filTau τ) =
            ∑ τ : K₀ →ₐ[E] L, ∑ j : Fin k.1,
              M.hodgeSlopesAtTau τ ⟨j.1, lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp k.2)⟩ := by
          refine sum_congr rfl fun τ _ ↦ (hmin τ k).trans ?_
          exact sum_fin_eq (hdim k) _ _ fun _ ↦ rfl
        rw [hcongr, Finset.sum_comm, prefixSum_eq_sum_castLE (Nat.lt_succ_iff.mp k.2)]
        push_cast
        rw [Finset.sum_div]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [LabeledFilteredPhiModule.avgHodgeSlopes_def, hcard]; rfl
      rw [← hsum_h, LabeledFilteredPhiModule.totalHodgeEndpoint_def, hwa_k]
      push_cast
      exact mul_div_cancel_left₀ _ hf0.ne'
    have hle_sub : prefixSum k.1 ν ≤
        ((M.subobject (U k) (hU k)).frobenius.newtonEndpoint v : ℚ) := by
      let Mk := M.subobject (U k) (hU k)
      let ΦW := Mk.linearizedFrobenius f hσ
      have hsr := splits_and_roots_le_of_invariant hsplit
        (semilinearPow_mem_of_stable M (hU k) f hσ)
      have hcp_eq := charpoly_subobject_linFrob M f hσ (U k) (hU k)
      have hspW : ΦW.toLinearMap.charpoly.Splits := hcp_eq ▸ hsr.1
      have hle_rts : ΦW.toLinearMap.charpoly.roots ≤ Φ₀.charpoly.roots := hcp_eq ▸ hsr.2
      have hr0 (α : K₀) (hα : α ∈ ΦW.toLinearMap.charpoly.roots) : α ≠ 0 :=
        rN0 (Multiset.mem_of_le hle_rts hα)
      have hdet_eq : (f : ℤ) * Mk.frobenius.newtonEndpoint v =
          (ΦW.toLinearMap.charpoly.roots.map v.intVal).sum := by
        let Mk' : _root_.FilteredPhiNModule p K₀ σ K₀ ↥(U k) :=
          { frobenius := Mk.frobenius, monodromy := Mk.monodromy,
            filtration := stepZFiltration K₀ (K₀ ⊗[K₀] ↥(U k)) 0,
            monodromy_nilpotent := Mk.monodromy_nilpotent,
            monodromy_frobenius := Mk.monodromy_frobenius,
            filtration_exhaustiveSeparatedDecreasing :=
              isExhaustiveSeparatedDecreasing_stepZFiltration 0 }
        have h1 := PaperLib.FilteredPhiNModule.intVal_det_linearizedFrobenius Mk' f hσ hv
        have hpow : ∀ r (y : ↥(U k)),
            PaperLib.FilteredPhiNModule.semilinearPow Mk' r y = Mk.semilinearPow r y :=
          Nat.rec (fun y ↦ by
            rw [PaperLib.FilteredPhiNModule.semilinearPow_zero, Mk.semilinearPow_zero])
            fun r ih y ↦ by
              rw [PaperLib.FilteredPhiNModule.semilinearPow_succ, Mk.semilinearPow_succ, ih]
        have hΦ_eq : (PaperLib.FilteredPhiNModule.linearizedFrobenius Mk' f hσ).toLinearMap =
            ΦW.toLinearMap := by
          apply LinearMap.ext; intro x
          dsimp only [ΦW]
          rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
            PaperLib.FilteredPhiNModule.linearizedFrobenius_apply,
            LabeledFilteredPhiModule.linearizedFrobenius_apply]
          exact hpow f x
        rw [_root_.FilteredPhiNModule.newtonEndpoint_def, hΦ_eq,
          Module.End.det_eq_prod_roots_charpoly_of_splits hspW, ivP v _ hr0] at h1
        exact h1.symm
      have hsum_W : (Mk.frobenius.newtonEndpoint v : ℚ) =
          (ΦW.toLinearMap.charpoly.roots.map fun α ↦ (v.intVal α : ℚ) / f).sum := by
        have hq : ((f : ℚ) * (Mk.frobenius.newtonEndpoint v : ℚ)) =
            (ΦW.toLinearMap.charpoly.roots.map fun α ↦ (v.intVal α : ℚ)).sum := by
          have := congrArg (Int.cast : ℤ → ℚ) hdet_eq
          push_cast at this
          rwa [Multiset.map_map] at this
        have hdiv : (Mk.frobenius.newtonEndpoint v : ℚ) =
            (ΦW.toLinearMap.charpoly.roots.map fun α ↦ (v.intVal α : ℚ)).sum / f := by
          rw [← hq, mul_div_cancel_left₀ _ hf0.ne']
        rw [hdiv, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
        simp only [div_eq_mul_inv]
      let g : K₀ → ℚ := fun α ↦ (v.intVal α : ℚ) / f
      have hcard_s : (ΦW.toLinearMap.charpoly.roots.map g).card = k.1 := by
        rw [Multiset.card_map, ← hspW.natDegree_eq_card_roots, LinearMap.charpoly_natDegree, hdim k]
      have hcard_l : (Φ₀.charpoly.roots.map g).card = finrank K₀ D := by
        rw [Multiset.card_map, ← hsplit.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
      rw [hsum_W]
      refine (prefixSum_sort_le_submultiset (Nat.lt_succ_iff.mp k.2) _ _
        (Multiset.map_le_map hle_rts) hcard_s hcard_l).trans_eq' ?_
      simp only [ν, LabeledFilteredPhiModule.linearizedNewtonSlopes_def]
      rfl
    have hmazur := M.mazur_inequality_of_split_slopes f hf hσ hcard hv hvp hWA hsplit k.1
      (Nat.lt_succ_iff.mp k.2)
    linarith
  intro r
  have h1 := hpre r.castSucc
  have h2 := hpre r.succ
  change prefixSum r.1 M.avgHodgeSlopes = prefixSum r.1 ν at h1
  change prefixSum (r.1 + 1) M.avgHodgeSlopes = prefixSum (r.1 + 1) ν at h2
  rw [prefixSum_succ r.2, prefixSum_succ r.2] at h2
  change M.avgHodgeSlopes r = ν r
  linarith

/-- Backward Hida--Geraghty ordinarity: under strictly monotone average Hodge slopes,
ordinarity yields a complete weakly admissible flag with minimal Hodge jumps. -/
theorem hasWeaklyAdmissibleFlagWithHodgeJumps_of_isOrdinary_of_strictMono
    {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L]
    [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : LabeledFilteredPhiModule p K₀ σ E L D)
    (f : ℕ) (hf : 0 < f) (hσ : σ ^ f = 1) (hcard : Fintype.card (K₀ →ₐ[E] L) = f)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hvp : 0 ≤ v (p : K₀)) (hWA : M.IsWeaklyAdmissible v)
    (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits)
    (hstrict : StrictMono M.avgHodgeSlopes)
    (hord : IsOrdinaryLabeledFilteredPhiModule M f hσ v hsplit) :
    HasWeaklyAdmissibleFlagWithHodgeJumps M v := by
  classical
  let n := finrank K₀ D
  let Φ := M.linearizedFrobenius f hσ
  let Φ₀ := Φ.toLinearMap
  let ν := M.linearizedNewtonSlopes f hσ v hsplit
  have hν_strict : StrictMono ν := fun i j hij ↦ by
    dsimp only [ν]; rw [← hord i, ← hord j]; exact hstrict hij
  have hf0 : (0 : ℚ) < f := Nat.cast_pos.mpr hf
  let g (α : K₀) : ℚ := (v.intVal α : ℚ) / f
  let rts := Φ₀.charpoly.roots
  let s := rts.map g
  let l := s.sort (· ≤ ·)
  have hlen : l.length = n := by
    rw [Multiset.length_sort, Multiset.card_map, ← hsplit.natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree]
  have hex_α (j : Fin n) : ∃ α ∈ rts, g α = ν j := by
    have hmem : ν j ∈ l := by
      simp only [ν, LabeledFilteredPhiModule.linearizedNewtonSlopes_def]
      exact List.getElem_mem _
    exact Multiset.mem_map.mp ((Multiset.mem_sort (· ≤ ·)).mp hmem)
  let c (j : Fin n) : ℤ := v.intVal (hex_α j).choose
  have hc_eq (j : Fin n) : (c j : ℚ) / f = ν j := (hex_α j).choose_spec.2
  have hc_mono : Monotone c := fun i j hij ↦ by
    have hq : (c i : ℚ) / f ≤ (c j : ℚ) / f := by rw [hc_eq, hc_eq]; exact hν_strict.monotone hij
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hf0).mp hq)
  let T : Fin (n + 1) → Finset K₀ :=
    Fin.cases ∅ fun j ↦ rts.toFinset.filter fun μ ↦ v.intVal μ ≤ c j
  let U : Fin (n + 1) → Submodule K₀ D := fun k ↦ ⨆ μ ∈ T k, Module.End.maxGenEigenspace Φ₀ μ
  have hU0 : U 0 = ⊥ := by simp [U, T]
  have hU_stab (k : Fin (n + 1)) : M.IsPhiNStable (U k) := by
    induction k using Fin.cases with
    | zero => simpa [U, T] using M.isPhiNStable_bot
    | succ j => exact M.isPhiNStable_biSup_maxGenEigenspace_le f hσ hv hvp (c j)
  have hU_mono : Monotone U := by
    intro a b hab
    have hT : T a ⊆ T b := by
      induction a using Fin.cases with
      | zero => simp [T]
      | succ i =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ j =>
          intro μ hμ
          simp only [T, Fin.cases_succ, Finset.mem_filter] at hμ ⊢
          exact ⟨hμ.1, hμ.2.trans (hc_mono (Fin.succ_le_succ_iff.mp hab))⟩
    exact iSup_le fun μ ↦ iSup_le fun hμ ↦ le_iSup₂ (f :=
      fun μ _ ↦ Module.End.maxGenEigenspace Φ₀ μ) μ (hT hμ)
  have hsucc_props (j : Fin n) :
      finrank K₀ (U j.succ) = j.1 + 1 ∧
      ((M.subobject (U j.succ) (hU_stab j.succ)).frobenius.newtonEndpoint v : ℚ) =
        prefixSum (j.1 + 1) ν := by
    let k := j.1 + 1
    have hkn : k ≤ n := j.2
    let rfilt := rts.filter fun μ ↦ v.intVal μ ≤ c j
    have htk : (l.take k).length = k := List.length_take_of_le (hlen ▸ hkn)
    have htake : l.take k = l.filter fun x ↦ decide (x ≤ ν j) :=
      tkF l _ k (hlen ▸ hkn)
        (fun i hi ↦ decide_eq_true (by
          have hli : l[i]'(hi.trans_le (hkn.trans_eq hlen.symm)) = ν ⟨i, hi.trans_le hkn⟩ := by
            simp only [ν, LabeledFilteredPhiModule.linearizedNewtonSlopes_def]; rfl
          rw [hli]; exact hν_strict.monotone (Fin.mk_le_mk.mpr (by omega))))
        fun i hi hki ↦ decide_eq_false (by
          have hli : l[i]'hi = ν ⟨i, hi.trans_eq hlen⟩ := by
            simp only [ν, LabeledFilteredPhiModule.linearizedNewtonSlopes_def]; rfl
          rw [hli]; exact not_le.mpr (hν_strict (Fin.mk_lt_mk.mpr (by omega))))
    have hms : (l.take k : Multiset ℚ) = rfilt.map g := by
      rw [htake, ← Multiset.filter_coe (p := (· ≤ ν j)) l, Multiset.sort_eq s (· ≤ ·)]
      change s.filter (· ≤ ν j) = _
      rw [Multiset.filter_map]
      congr 1
      simp only [rfilt, g, Function.comp_apply, ← hc_eq j, div_le_div_iff_of_pos_right hf0,
        Int.cast_le]
    have hcnt (μ : K₀) (hμ : μ ∈ T j.succ) : Multiset.count μ rfilt = Multiset.count μ rts := by
      have hμ' : μ ∈ rts.toFinset.filter fun μ ↦ v.intVal μ ≤ c j := hμ
      rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hμ').2 h]
    have hrT : rfilt.toFinset = T j.succ := Multiset.toFinset_filter _ _
    have hdim_j : finrank K₀ (U j.succ) = k := by
      change finrank K₀ ↥(⨆ μ ∈ T j.succ, Module.End.maxGenEigenspace Φ₀ μ) = k
      rw [M.finrank_biSup_maxGenEigenspace f hσ (T j.succ), ← hrT,
        ← sum_congr rfl fun μ hμ ↦ hcnt μ (hrT ▸ hμ), Multiset.toFinset_sum_count_eq,
        ← Multiset.card_map g rfilt, ← hms, Multiset.coe_card, htk]
    have hnewt_j : ((M.subobject (U j.succ) (hU_stab j.succ)).frobenius.newtonEndpoint v : ℚ) =
        prefixSum k ν := by
      have hsm : (rfilt.map g).sum =
          ((∑ μ ∈ T j.succ, (Multiset.count μ rts : ℤ) * v.intVal μ : ℤ) : ℚ) / f := by
        rw [Finset.sum_multiset_map_count, hrT]
        simp only [g, nsmul_eq_mul, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
        congr 1; push_cast
        exact sum_congr rfl fun μ hμ ↦ by rw [hcnt μ hμ]
      have hne : (f : ℤ) *
          ((M.subobject (U j.succ) (hU_stab j.succ)).frobenius.newtonEndpoint v) =
          ∑ μ ∈ T j.succ, (Multiset.count μ rts : ℤ) * v.intVal μ :=
        M.intVal_newtonEndpoint_biSup_maxGenEigenspace f hσ hv (T j.succ)
          (Finset.filter_subset _ _) (hU_stab j.succ)
      have hne_q : (f : ℚ) *
          ((M.subobject (U j.succ) (hU_stab j.succ)).frobenius.newtonEndpoint v : ℚ) =
          ((∑ μ ∈ T j.succ, (Multiset.count μ rts : ℤ) * v.intVal μ : ℤ) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) hne; push_cast at this ⊢; exact this
      rw [prefixSum_eq_sum_castLE hkn]
      have hsum_take : (l.take k).sum = ∑ r : Fin k, ν (Fin.castLE hkn r) := by
        have hl_eq : List.ofFn (fun r : Fin k ↦ (l.take k)[r.1]'(r.2.trans_eq htk.symm)) =
            l.take k :=
          List.ext_getElem (by simp only [List.length_ofFn, htk]) fun i hi _ ↦ by
            simp only [List.getElem_ofFn]
        calc (l.take k).sum
            = (List.ofFn (fun r : Fin k ↦
                (l.take k)[r.1]'(r.2.trans_eq htk.symm))).sum := by rw [hl_eq]
          _ = ∑ r : Fin k, (l.take k)[r.1]'(r.2.trans_eq htk.symm) := List.sum_ofFn
          _ = ∑ r : Fin k, ν (Fin.castLE hkn r) := by
              refine sum_congr rfl fun r _ ↦ ?_
              simp only [ν, LabeledFilteredPhiModule.linearizedNewtonSlopes_def, List.getElem_take]
              rfl
      rw [← hsum_take, ← Multiset.sum_coe, hms, hsm, ← hne_q,
        mul_div_cancel_left₀ _ hf0.ne']
    exact ⟨hdim_j, hnewt_j⟩
  have hdim_all (k : Fin (n + 1)) : finrank K₀ (U k) = k.1 := by
    induction k using Fin.cases with
    | zero => simp [hU0]
    | succ j => exact (hsucc_props j).1
  have hstep : ∀ j : Fin n, finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1 := fun j ↦ by
    rw [hdim_all j.succ, hdim_all j.castSucc]; rfl
  have hU_top : U (Fin.last n) = ⊤ := eq_top_of_finrank_eq (hdim_all (Fin.last n))
  have hnewt_all (k : Fin (n + 1)) :
      ((M.subobject (U k) (hU_stab k)).frobenius.newtonEndpoint v : ℚ) = prefixSum k.1 ν := by
    induction k using Fin.cases with
    | zero =>
      have hsub : Subsingleton ↥(U 0) := Module.finrank_zero_iff.mp (hdim_all 0)
      have h0' : (M.subobject (U 0) (hU_stab 0)).frobenius.newtonEndpoint v = 0 := by
        rw [LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
        have hdet : ((finBasis K₀ ↥(U 0)).semilinearToMatrix
            (M.subobject (U 0) (hU_stab 0)).frobenius.toLinearMap).det = 1 :=
          Matrix.det_eq_one_of_card_eq_zero (by simp [hdim_all 0])
        rw [hdet, v.intVal_one]
      simp [h0', prefixSum_zero]
    | succ j => exact (hsucc_props j).2
  have hwa_min (k : Fin (n + 1)) :
      (M.subobject (U k) (hU_stab k)).IsWeaklyAdmissible v ∧
      ∀ τ : K₀ →ₐ[E] L, hodgeEndpoint ((M.subobject (U k) (hU_stab k)).filTau τ) =
        ∑ r : Fin (finrank K₀ (U k)), M.hodgeSlopesAtTau τ ⟨r.1,
          lt_of_lt_of_le r.2 (finrank_le _)⟩ := by
    let Mk := M.subobject (U k) (hU_stab k)
    have hsum_ord : (Mk.totalNewtonEndpoint v : ℤ) =
        ∑ τ : K₀ →ₐ[E] L, ∑ r : Fin (finrank K₀ (U k)),
          M.hodgeSlopesAtTau τ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩ := by
      have h1 : (Mk.frobenius.newtonEndpoint v : ℚ) = prefixSum k.1 M.avgHodgeSlopes := by
        rw [hnewt_all k, prefixSum_eq_sum_castLE (Nat.lt_succ_iff.mp k.2),
          prefixSum_eq_sum_castLE (Nat.lt_succ_iff.mp k.2)]
        exact sum_congr rfl fun r _ ↦ (hord _).symm
      rw [prefixSum_eq_sum_castLE (Nat.lt_succ_iff.mp k.2)] at h1
      have h2 : (Mk.totalNewtonEndpoint v : ℚ) =
          ((∑ τ : K₀ →ₐ[E] L, ∑ r : Fin (finrank K₀ (U k)),
            M.hodgeSlopesAtTau τ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩ : ℤ) : ℚ) := by
        rw [LabeledFilteredPhiModule.totalNewtonEndpoint_def, hcard]
        push_cast
        rw [h1]
        have hreidx : (∑ r : Fin k.1, M.avgHodgeSlopes (Fin.castLE (Nat.lt_succ_iff.mp k.2) r)) =
            ∑ r : Fin (finrank K₀ (U k)), M.avgHodgeSlopes ⟨r.1,
              lt_of_lt_of_le r.2 (finrank_le _)⟩ :=
          sum_fin_eq (hdim_all k).symm _ _ fun _ ↦ rfl
        rw [hreidx, Finset.mul_sum]
        have hswap : (∑ r : Fin (finrank K₀ (U k)), (f : ℚ) *
            M.avgHodgeSlopes ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩) =
            ∑ r : Fin (finrank K₀ (U k)), ∑ τ : K₀ →ₐ[E] L,
              (M.hodgeSlopesAtTau τ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩ : ℚ) := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [LabeledFilteredPhiModule.avgHodgeSlopes_def, hcard]
          push_cast
          exact mul_div_cancel₀ _ hf0.ne'
        rw [hswap, Finset.sum_comm]
      exact Int.cast_injective h2
    have hle_τ (τ : K₀ →ₐ[E] L) :
        ∑ r : Fin (finrank K₀ (U k)), M.hodgeSlopesAtTau τ ⟨r.1,
          lt_of_lt_of_le r.2 (finrank_le _)⟩ ≤
          hodgeEndpoint (Mk.filTau τ) := by
      let Wτ := LinearMap.range ((U k).subtype.baseChange (TauScalar τ.toRingHom))
      let eτ : (TauScalar τ.toRingHom ⊗[K₀] ↥(U k)) ≃ₗ[TauScalar τ.toRingHom] Wτ :=
        LinearEquiv.ofInjective _ (by
          let ⟨r, hr⟩ := (U k).subtype.exists_leftInverse_of_injective
            (LinearMap.ker_eq_bot.mpr (U k).injective_subtype)
          exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun
            (by rw [← LinearMap.baseChange_comp, hr, baseChange_id] :
              (r.baseChange _) ∘ₗ ((U k).subtype.baseChange _) = _) z)
      have hdimτ : finrank (TauScalar τ.toRingHom) Wτ = finrank K₀ ↥(U k) :=
        eτ.symm.finrank_eq.trans finrank_baseChange
      have hfil : pullbackZFiltration eτ.toLinearMap (pullbackZFiltration Wτ.subtype (M.filTau τ)) =
          Mk.filTau τ := by ext i z; simp [Mk, LabeledFilteredPhiModule.subobject_filTau, eτ]; rfl
      rw [← hfil]; erw [hodgeEndpoint_pullback_linearEquiv eτ]
      refine le_trans (le_of_eq ?_)
        (sum_hodgeSlopesSorted_le_hodgeEndpoint_comap (M.filTau_esd τ) Wτ)
      exact sum_fin_eq hdimτ.symm _ _ fun _ ↦ by
        rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def]; rfl
    have hle_tot : Mk.totalHodgeEndpoint ≤ Mk.totalNewtonEndpoint v :=
      (LabeledFilteredPhiModule.isWeaklyAdmissible_iff.mp hWA).2 (U k) (hU_stab k)
    have hsum_τ_le : ∑ τ : K₀ →ₐ[E] L, ∑ r : Fin (finrank K₀ (U k)),
        M.hodgeSlopesAtTau τ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩ ≤ Mk.totalHodgeEndpoint := by
      rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def]
      exact sum_le_sum fun τ _ ↦ hle_τ τ
    have heq_tot : Mk.totalHodgeEndpoint = Mk.totalNewtonEndpoint v := by omega
    refine ⟨isWeaklyAdmissible_subobject_of_totalEndpoints_eq hv hWA (hU_stab k) heq_tot,
      fun τ ↦ ?_⟩
    have hzero : ∑ τ' : K₀ →ₐ[E] L, (hodgeEndpoint (Mk.filTau τ') -
        ∑ r : Fin (finrank K₀ (U k)), M.hodgeSlopesAtTau τ' ⟨r.1,
          lt_of_lt_of_le r.2 (finrank_le _)⟩) =
        0 := by
      rw [Finset.sum_sub_distrib, ← LabeledFilteredPhiModule.totalHodgeEndpoint_def, heq_tot,
        hsum_ord, sub_self]
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦
      sub_nonneg.mpr (hle_τ τ')).mp hzero τ (mem_univ τ)
    exact sub_eq_zero.mp hmem
  exact ⟨U, hU_stab, hU0, hU_top, hU_mono, fun j ↦ (hwa_min j).1, hstep, fun τ j ↦ (hwa_min j).2 τ⟩

/-- Sharp `f ≥ 1` Hida--Geraghty ordinarity equivalence under strictly monotone Hodge slopes. -/
theorem hasWeaklyAdmissibleFlagWithHodgeJumps_iff_isOrdinary_of_strictMono
    {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {E L : Type*} [Field E] [Field L]
    [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : LabeledFilteredPhiModule p K₀ σ E L D)
    (f : ℕ) (hf : 0 < f) (hσ : σ ^ f = 1) (hcard : Fintype.card (K₀ →ₐ[E] L) = f)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hvp : 0 ≤ v (p : K₀)) (hWA : M.IsWeaklyAdmissible v)
    (hsplit : (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits)
    (hstrict : StrictMono M.avgHodgeSlopes) :
    HasWeaklyAdmissibleFlagWithHodgeJumps M v ↔
      IsOrdinaryLabeledFilteredPhiModule M f hσ v hsplit :=
  ⟨isOrdinaryLabeledFilteredPhiModule_of_hasWeaklyAdmissibleFlagWithHodgeJumps M f hf hσ hcard hv
      hvp hWA hsplit,
   hasWeaklyAdmissibleFlagWithHodgeJumps_of_isOrdinary_of_strictMono M f hf hσ hcard hv hvp hWA
      hsplit hstrict⟩

/-- Any complete `φ`-stable flag forces the linearized Frobenius charpoly to split over `K₀`. -/
theorem splits_linearizedFrobenius_of_completeFlag {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {E L : Type*} [Field E] [Field L] [Algebra E K₀] [Algebra E L] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : LabeledFilteredPhiModule p K₀ σ E L D)
    (f : ℕ) (hσ : σ ^ f = 1) {U : Fin (finrank K₀ D + 1) → Submodule K₀ D}
    (hU : ∀ j, M.IsPhiNStable (U j)) (h0 : U 0 = ⊥) (htop : U (Fin.last (finrank K₀ D)) = ⊤)
    (hmono : Monotone U)
    (hstep : ∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1) :
    (M.linearizedFrobenius f hσ).toLinearMap.charpoly.Splits := by
  have hrec : ∀ m (hm : m < finrank K₀ D + 1),
      ((M.subobject (U ⟨m, hm⟩) (hU _)).linearizedFrobenius f hσ).toLinearMap.charpoly.Splits := by
    intro m hm
    induction m with
    | zero =>
      have hfd : finrank K₀ ↥(U ⟨0, hm⟩) = 0 := by
        rw [show (⟨0, hm⟩ : Fin (finrank K₀ D + 1)) = 0 from rfl, h0, finrank_bot]
      exact Polynomial.Splits.of_natDegree_le_one (by
        rw [LinearMap.charpoly_natDegree, hfd]; exact Nat.zero_le 1)
    | succ k ih =>
      let j : Fin (finrank K₀ D) := ⟨k, Nat.lt_of_succ_lt_succ hm⟩
      let S₀ := M.subobject (U j.castSucc) (hU j.castSucc)
      let S₁ := M.subobject (U j.succ) (hU j.succ)
      let U₀' := (U j.castSucc).comap (U j.succ).subtype
      have hle : U j.castSucc ≤ U j.succ := hmono j.castSucc_le_succ
      let ι : ↥(U j.castSucc) →ₗ[K₀] ↥(U j.succ) := Submodule.inclusion hle
      let π : ↥(U j.succ) →ₗ[K₀] (↥(U j.succ) ⧸ U₀') := U₀'.mkQ
      let Φ₀ := (S₀.linearizedFrobenius f hσ).toLinearMap
      let Φ₁ := (S₁.linearizedFrobenius f hσ).toLinearMap
      have hU₀' : S₁.IsPhiNStable U₀' := LabeledFilteredPhiModule.isPhiNStable_iff.mpr
        ⟨fun x hx ↦ by
           change (S₁.frobenius x : D) ∈ U j.castSucc
           rw [M.coe_subobject_frobenius]
           exact (LabeledFilteredPhiModule.isPhiNStable_iff.mp (hU j.castSucc)).1 x.1 hx,
         fun x hx ↦ by
           change (S₁.monodromy x : D) ∈ U j.castSucc
           rw [M.coe_subobject_monodromy]
           exact (LabeledFilteredPhiModule.isPhiNStable_iff.mp (hU j.castSucc)).2 x.1 hx⟩
      let Q := S₁.quotient U₀' hU₀'
      let ΦQ := (Q.linearizedFrobenius f hσ).toLinearMap
      have hcomm1 : Φ₁ ∘ₗ ι = ι ∘ₗ Φ₀ := LinearMap.ext fun x ↦ Subtype.ext (by
        dsimp only [Φ₁, Φ₀, ι]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion,
          M.coe_subobject_linearizedFrobenius, M.coe_subobject_linearizedFrobenius]
        rfl)
      have hcomm2 : π ∘ₗ Φ₁ = ΦQ ∘ₗ π := LinearMap.ext fun x ↦ by
        have hq : ∀ r (y : ↥(U j.succ)), Q.semilinearPow r (π y) = π (S₁.semilinearPow r y) :=
          Nat.rec (fun _ ↦ by rw [Q.semilinearPow_zero, S₁.semilinearPow_zero])
            (fun r ih' y ↦ by
              rw [Q.semilinearPow_succ, S₁.semilinearPow_succ, ih']
              dsimp only [Q, π]
              change (S₁.quotient U₀' hU₀').frobenius (Submodule.Quotient.mk _) =
                Submodule.Quotient.mk _
              exact S₁.quotient_frobenius_mk U₀' hU₀' _)
        dsimp only [ΦQ, Φ₁]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.coe_toLinearMap, LabeledFilteredPhiModule.linearizedFrobenius_apply,
          LabeledFilteredPhiModule.linearizedFrobenius_apply]
        exact (hq f x).symm
      have hex : Exact ι π := fun x ↦ by
        simp [ι, π, Submodule.Quotient.mk_eq_zero, U₀', Set.mem_range, Subtype.ext_iff]
      have hmul : Φ₁.charpoly = Φ₀.charpoly * ΦQ.charpoly :=
        LinearMap.charpoly_eq_mul_of_exact (Submodule.inclusion_injective hle) U₀'.mkQ_surjective
          hex hcomm1 hcomm2
      have hdimQ : finrank K₀ (↥(U j.succ) ⧸ U₀') = 1 := by
        have hq := Submodule.finrank_quotient_add_finrank U₀'
        have heq : finrank K₀ ↥U₀' = finrank K₀ ↥(U j.castSucc) :=
          (comapSubtypeEquivOfLe hle).finrank_eq
        have hs := hstep j
        omega
      have hspQ : ΦQ.charpoly.Splits :=
        Polynomial.Splits.of_natDegree_le_one (by rw [LinearMap.charpoly_natDegree, hdimQ])
      exact hmul ▸ (ih (Nat.lt_succ_of_lt j.2)).mul hspQ
  let e : ↥(U (Fin.last (finrank K₀ D))) ≃ₗ[K₀] D :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  have hchar : (M.linearizedFrobenius f hσ).toLinearMap.charpoly =
      ((M.subobject (U (Fin.last (finrank K₀ D))) (hU _)).linearizedFrobenius
        f hσ).toLinearMap.charpoly := by
    let b := finBasis K₀ ↥(U (Fin.last (finrank K₀ D)))
    rw [← charpoly_toMatrix _ (b.map e), ← charpoly_toMatrix _ b]
    congr 1; ext i j
    rw [toMatrix_apply, toMatrix_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      Module.Basis.map_apply, Module.Basis.map_repr]
    simp only [LinearEquiv.trans_apply]
    refine congrArg (fun x ↦ b.repr x i) ?_
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    change M.linearizedFrobenius f hσ (b j : D) =
      ((M.subobject (U (Fin.last (finrank K₀ D))) (hU _)).linearizedFrobenius
        f hσ (b j) : D)
    rw [M.coe_subobject_linearizedFrobenius]
  exact hchar ▸ hrec (finrank K₀ D) (Nat.lt_succ_self _)

/-- Unconditional `f = 1` ordinarity equivalence over an unramified base
(`|Hom_E(K₀, L)| = 1`, `σ = 1`). -/
theorem hasWeaklyAdmissibleFlag_monotone_iff_isOrdinary_of_unramified
    {p : ℕ} {K₀ : Type*} [Field K₀] {E L : Type*} [Field E] [Field L]
    [Algebra E K₀] [Algebra E L] [Fintype (K₀ →ₐ[E] L)]
    (hcard : Fintype.card (K₀ →ₐ[E] L) = 1) {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D]
    (M : LabeledFilteredPhiModule p K₀ (RingEquiv.refl K₀) E L D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : 0 ≤ v (p : K₀)) (hWA : M.IsWeaklyAdmissible v)
    (τ₀ : K₀ →ₐ[E] L) (hreg : StrictMono (M.hodgeSlopesAtTau τ₀)) :
    (∃ (U : Fin (finrank K₀ D + 1) → Submodule K₀ D) (hU : ∀ j, M.IsPhiNStable (U j)),
      U 0 = ⊥ ∧ U (Fin.last (finrank K₀ D)) = ⊤ ∧ Monotone U ∧
        (∀ j, (M.subobject (U j) (hU j)).IsWeaklyAdmissible v) ∧
        (∀ j : Fin (finrank K₀ D), finrank K₀ (U j.succ) = finrank K₀ (U j.castSucc) + 1) ∧
        Monotone (fun j : Fin (finrank K₀ D) ↦
          (M.subobject (U j.succ) (hU j.succ)).frobenius.newtonEndpoint v -
          (M.subobject (U j.castSucc) (hU j.castSucc)).frobenius.newtonEndpoint v)) ↔
    ∃ hsplit : (M.linearizedFrobenius 1 (pow_one _)).toLinearMap.charpoly.Splits,
      IsOrdinaryLabeledFilteredPhiModule M 1 (pow_one _) v hsplit := by
  have huniq : Unique (K₀ →ₐ[E] L) := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
  have hτ_eq (τ : K₀ →ₐ[E] L) : τ = τ₀ := Subsingleton.elim τ τ₀
  have havg_eq (r : Fin (finrank K₀ D)) : M.avgHodgeSlopes r = (M.hodgeSlopesAtTau τ₀ r : ℚ) := by
    simp only [LabeledFilteredPhiModule.avgHodgeSlopes_def, hcard, Fintype.sum_unique]
    simp [hτ_eq]
  have hstrict_avg : StrictMono M.avgHodgeSlopes := fun i j hij ↦ by
    rw [havg_eq i, havg_eq j]; exact Int.cast_lt.mpr (hreg hij)
  have hv_sig : v.IsSigmaInvariant (RingEquiv.refl K₀).toRingHom :=
    AddValuation.isSigmaInvariant_id v
  constructor
  · rintro ⟨U, hU, h0, htop, hmono, hU_wa, hstep, hs_mono⟩
    have hsplit := splits_linearizedFrobenius_of_completeFlag M 1 (pow_one _) hU h0 htop hmono hstep
    refine ⟨hsplit, ?_⟩
    let n := finrank K₀ D
    let s : Fin n → ℤ := fun j ↦
      (M.subobject (U j.succ) (hU j.succ)).frobenius.newtonEndpoint v -
      (M.subobject (U j.castSucc) (hU j.castSucc)).frobenius.newtonEndpoint v
    have hdim := finrank_flag_step U h0 hstep
    have hgr_step (j : Fin n) (i : ℤ) :
        zGradedDim ((M.subobject (U j.succ) (hU j.succ)).filTau τ₀) i =
        zGradedDim ((M.subobject (U j.castSucc) (hU j.castSucc)).filTau τ₀) i +
        (if i = s j then 1 else 0) := by
      let S₀ := M.subobject (U j.castSucc) (hU j.castSucc)
      let S₁ := M.subobject (U j.succ) (hU j.succ)
      let U₀' := (U j.castSucc).comap (U j.succ).subtype
      have hle := hmono j.castSucc_le_succ
      let ι : ↥(U j.castSucc) →ₗ[K₀] ↥(U j.succ) := Submodule.inclusion hle
      let π : ↥(U j.succ) →ₗ[K₀] (↥(U j.succ) ⧸ U₀') := U₀'.mkQ
      have hex : Exact ι π := fun x ↦ by
        simp [ι, π, Submodule.Quotient.mk_eq_zero, U₀', Set.mem_range, Subtype.ext_iff]
      have hιK : Injective (ι.baseChange (TauScalar τ₀.toRingHom)) := by
        let ⟨r, hr⟩ := ι.exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hle))
        exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun
          (by rw [← LinearMap.baseChange_comp, hr, baseChange_id] :
            (r.baseChange _) ∘ₗ (ι.baseChange _) = _) z
      have hexK : Exact (ι.baseChange (TauScalar τ₀.toRingHom))
          (π.baseChange (TauScalar τ₀.toRingHom)) :=
        lTensor_exact _ hex U₀'.mkQ_surjective
      have hpb : pullbackZFiltration (ι.baseChange (TauScalar τ₀.toRingHom)) (S₁.filTau τ₀) =
          S₀.filTau τ₀ := by
        ext m z
        simp only [S₀, S₁, LabeledFilteredPhiModule.subobject_filTau, pullbackZFiltration_apply,
          Submodule.mem_comap]
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
        rfl
      have hzg := zGradedDim_eq_add_of_exact hιK hexK (S₁.filTau_esd τ₀) i
      rw [hpb] at hzg
      rw [hzg]; congr 1
      let Fq := pushforwardZFiltration (π.baseChange (TauScalar τ₀.toRingHom)) (S₁.filTau τ₀)
      have hFq_esd : IsExhaustiveSeparatedDecreasing Fq := by
        have hU₀' : S₁.IsPhiNStable U₀' := LabeledFilteredPhiModule.isPhiNStable_iff.mpr
          ⟨fun x hx ↦ by
             change (S₁.frobenius x : D) ∈ U j.castSucc
             rw [M.coe_subobject_frobenius]
             exact (LabeledFilteredPhiModule.isPhiNStable_iff.mp (hU j.castSucc)).1 x.1 hx,
           fun x hx ↦ by
             change (S₁.monodromy x : D) ∈ U j.castSucc
             rw [M.coe_subobject_monodromy]
             exact (LabeledFilteredPhiModule.isPhiNStable_iff.mp (hU j.castSucc)).2 x.1 hx⟩
        have heq : Fq = (S₁.quotient U₀' hU₀').filTau τ₀ :=
          (LabeledFilteredPhiModule.quotient_filTau S₁ U₀' hU₀' τ₀).symm
        rw [heq]
        exact (S₁.quotient U₀' hU₀').filTau_esd τ₀
      have hdimQ : finrank (TauScalar τ₀.toRingHom)
          (TauScalar τ₀.toRingHom ⊗[K₀] (↥(U j.succ) ⧸ U₀')) = 1 := by
        rw [finrank_baseChange]
        have hq := Submodule.finrank_quotient_add_finrank U₀'
        have heq : finrank K₀ ↥U₀' = finrank K₀ ↥(U j.castSucc) :=
          (comapSubtypeEquivOfLe hle).finrank_eq
        have hs := hstep j
        omega
      obtain ⟨bQ, wQ, hwQ⟩ := hFq_esd.exists_isAdaptedZBasis
      have hwQ_const (r : Fin (finrank (TauScalar τ₀.toRingHom)
          (TauScalar τ₀.toRingHom ⊗[K₀] (↥(U j.succ) ⧸ U₀')))) : wQ r = hodgeEndpoint Fq := by
        rw [hwQ.hodgeEndpoint_eq_sum]
        exact (Finset.sum_eq_single r (fun _ _ h ↦ absurd (Fin.ext (by omega)) h)
          fun h ↦ absurd (mem_univ _) h).symm
      have hHE_Fq : hodgeEndpoint Fq = s j := by
        have hHE_add : hodgeEndpoint (S₁.filTau τ₀) =
          hodgeEndpoint (S₀.filTau τ₀) + hodgeEndpoint Fq :=
          hodgeEndpoint_eq_add_of_strict_exact hιK
            (LinearMap.lTensor_surjective _ U₀'.mkQ_surjective) hexK (S₀.filTau_esd τ₀)
            (S₁.filTau_esd τ₀) hFq_esd (fun m ↦ by rw [← hpb, pullbackZFiltration_apply])
            fun m ↦ rfl
        have hwa1 := (LabeledFilteredPhiModule.isWeaklyAdmissible_iff.mp (hU_wa j.succ)).1
        have hwa0 := (LabeledFilteredPhiModule.isWeaklyAdmissible_iff.mp (hU_wa j.castSucc)).1
        rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def,
          LabeledFilteredPhiModule.totalNewtonEndpoint_def, hcard, Fintype.sum_unique,
          Nat.cast_one, one_mul, hτ_eq default] at hwa1 hwa0
        change hodgeEndpoint (S₁.filTau τ₀) = S₁.frobenius.newtonEndpoint v at hwa1
        change hodgeEndpoint (S₀.filTau τ₀) = S₀.frobenius.newtonEndpoint v at hwa0
        change hodgeEndpoint Fq = S₁.frobenius.newtonEndpoint v - S₀.frobenius.newtonEndpoint v
        omega
      have hc : zGradedDim Fq i = (Finset.univ.filter fun r ↦ wQ r = i).card := by
        have hl (k) : (Finset.univ.filter fun r ↦ k ≤ wQ r).card =
            finrank (TauScalar τ₀.toRingHom) (Fq k) := by
          rw [hwQ.finrank_eq_card k, Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hp : (Finset.univ.filter fun r ↦ wQ r = i).card +
            (Finset.univ.filter fun r ↦ i + 1 ≤ wQ r).card =
            (Finset.univ.filter fun r ↦ i ≤ wQ r).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]
          congr 1; ext r
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rintro (rfl | h) <;> omega, fun h ↦ by omega⟩
        rw [hl, hl] at hp
        have hz := zGradedDim_eq_sub (hFq_esd.antitone (by omega : i ≤ i + 1))
        omega
      rw [hc]
      have h0_eq : (Finset.univ.filter fun r ↦ wQ r = i).card = if i = s j then 1 else 0 := by
        let r0 : Fin (finrank (TauScalar τ₀.toRingHom)
            (TauScalar τ₀.toRingHom ⊗[K₀] (↥(U j.succ) ⧸ U₀'))) := ⟨0, by omega⟩
        have hw0 : wQ r0 = s j := (hwQ_const r0).trans hHE_Fq
        split_ifs with his
        · rw [Finset.card_eq_one]
          refine ⟨r0, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_univ r0, by rw [hw0, his]⟩, fun r _ ↦ Fin.ext (by omega)⟩⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _ hr
          exact his (hr.symm.trans ((hwQ_const r).trans hHE_Fq))
      exact h0_eq
    have hgr_sum : ∀ (k : Fin (n + 1)) (i : ℤ),
        zGradedDim ((M.subobject (U k) (hU k)).filTau τ₀) i =
          ∑ j : Fin k.1, if i =
            s ⟨j.1, lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp k.2)⟩ then 1 else 0 := by
      intro k
      induction k using Fin.induction with
      | zero =>
        intro i
        have hfd : finrank (TauScalar τ₀.toRingHom)
            (TauScalar τ₀.toRingHom ⊗[K₀] ↥(U 0)) = 0 := by
          rw [finrank_baseChange, h0, finrank_bot]
        have : Subsingleton (TauScalar τ₀.toRingHom ⊗[K₀] ↥(U 0)) :=
          Module.finrank_zero_iff.mp hfd
        have htop_bot : ((M.subobject (U 0) (hU 0)).filTau τ₀ i) =
            ((M.subobject (U 0) (hU 0)).filTau τ₀ (i + 1)) := Subsingleton.elim _ _
        have hz := zGradedDim_eq_sub ((M.subobject (U 0) (hU 0)).filTau_esd τ₀ |>.antitone
          (by omega : i ≤ i + 1))
        rw [htop_bot] at hz
        have h0' : zGradedDim ((M.subobject (U 0) (hU 0)).filTau τ₀) i = 0 := by omega
        rw [h0']
        have hzero : (∑ j : Fin (0 : Fin (n + 1)).1,
            if i = s ⟨j.1, lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp (0 : Fin (n + 1)).2)⟩ then 1
            else 0) = 0 := Finset.sum_empty
        exact hzero.symm
      | succ j ih =>
        intro i
        rw [hgr_step j i, ih i]
        change ((∑ r : Fin j.1, if i = s ⟨r.1, _⟩ then 1 else 0) + if i = s j then 1 else 0) =
          ∑ r : Fin (j.1 + 1), if i = s ⟨r.1, lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp j.succ.2)⟩
            then 1 else 0
        rw [Fin.sum_univ_castSucc]
        simp
    have hgr_full (i : ℤ) :
        zGradedDim (M.filTau τ₀) i = (Finset.univ.filter fun j : Fin n ↦ s j = i).card := by
      let e : ↥(U (Fin.last n)) ≃ₗ[K₀] D := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
      have hgr_eq : zGradedDim (M.filTau τ₀) i =
          zGradedDim ((M.subobject (U (Fin.last n)) (hU (Fin.last n))).filTau τ₀) i := by
        rw [LabeledFilteredPhiModule.subobject_filTau]
        have hpb : pullbackZFiltration ((U (Fin.last n)).subtype.baseChange
              (TauScalar τ₀.toRingHom)) (M.filTau τ₀) =
            pullbackZFiltration (e.baseChange K₀ (TauScalar τ₀.toRingHom) _ _).toLinearMap
              (M.filTau τ₀) := by
          ext m z; simp [e]; rfl
        rw [hpb, zGradedDim_pullback_linearEquiv]
      rw [hgr_eq, hgr_sum (Fin.last n) i]
      rw [Finset.card_filter]
      exact sum_congr rfl fun j _ ↦ by simp [eq_comm]
    have hcount_h (i : ℤ) :
        (Finset.univ.filter fun r : Fin n ↦ M.hodgeSlopesAtTau τ₀ r = i).card =
          (Finset.univ.filter fun j : Fin n ↦ s j = i).card := by
      have hc := count_hodgeSlopesSorted (M.filTau_esd τ₀) i
      rw [hgr_full i] at hc
      have heq : (Finset.univ.filter fun r : Fin n ↦ M.hodgeSlopesAtTau τ₀ r = i).card =
          (Finset.univ.filter
            fun r : Fin (finrank (TauScalar τ₀.toRingHom) (TauScalar τ₀.toRingHom ⊗[K₀] D)) ↦
              hodgeSlopesSorted (M.filTau τ₀) r = i).card := by
        refine Finset.card_bij (fun r _ ↦ r.cast finrank_baseChange.symm)
          (fun _ h ↦ Finset.mem_filter.mpr ⟨mem_univ _, by
            simpa [LabeledFilteredPhiModule.hodgeSlopesAtTau_def] using (Finset.mem_filter.mp h).2⟩)
          (fun a _ b _ h ↦ Fin.ext (by
            have hv : (a.cast finrank_baseChange.symm).1 = (b.cast finrank_baseChange.symm).1 :=
              congrArg Fin.val h
            exact hv)) fun r hr ↦
          ⟨r.cast finrank_baseChange, Finset.mem_filter.mpr ⟨mem_univ _, by
            have heq' : (r.cast finrank_baseChange).cast finrank_baseChange.symm = r := by
              ext; rfl
            rw [LabeledFilteredPhiModule.hodgeSlopesAtTau_def]
            dsimp only
            rw [heq']
            exact (Finset.mem_filter.mp hr).2⟩, by ext; rfl⟩
      exact heq.trans hc
    have h_eq_s : M.hodgeSlopesAtTau τ₀ = s :=
      eq_monotone_of_card_eq (M.monotone_hodgeSlopesAtTau τ₀) hs_mono hcount_h
    have hcp_s : (M.linearizedFrobenius 1 (pow_one _)).toLinearMap.charpoly.roots.map
        (fun α : K₀ ↦ (v.intVal α : ℚ)) =
          (List.ofFn fun j : Fin n ↦ (s j : ℚ) : Multiset ℚ) := by
      have hrec_p : ∀ m (hm : m < n + 1),
          ((M.subobject (U ⟨m,
            hm⟩) (hU _)).linearizedFrobenius 1 (pow_one _)).toLinearMap.charpoly.roots.map
            (fun α : K₀ ↦ (v.intVal α : ℚ)) =
            (List.ofFn fun j : Fin m ↦ (s ⟨j.1, lt_of_lt_of_le j.2 (Nat.lt_succ_iff.mp hm)⟩ : ℚ) :
              Multiset ℚ) := by
        intro m hm
        induction m with
        | zero =>
          have hfd : finrank K₀ ↥(U ⟨0, hm⟩) = 0 := by
            rw [show (⟨0, hm⟩ : Fin (n + 1)) = 0 from rfl, h0, finrank_bot]
          have hcp : ((M.subobject (U ⟨0, hm⟩) (hU _)).linearizedFrobenius 1
              (pow_one _)).toLinearMap.charpoly = 1 :=
            Polynomial.eq_one_of_monic_natDegree_zero
              (LinearMap.charpoly_monic _) (by rw [LinearMap.charpoly_natDegree, hfd])
          rw [hcp]; simp
        | succ k ih =>
          let j : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hm⟩
          let S₀ := M.subobject (U j.castSucc) (hU j.castSucc)
          let S₁ := M.subobject (U j.succ) (hU j.succ)
          let U₀' := (U j.castSucc).comap (U j.succ).subtype
          have hle := hmono j.castSucc_le_succ
          let ι := Submodule.inclusion hle
          let π := U₀'.mkQ
          have hU₀' : S₁.IsPhiNStable U₀' := LabeledFilteredPhiModule.isPhiNStable_iff.mpr
            ⟨fun x hx ↦ by
               change (S₁.frobenius x : D) ∈ U j.castSucc
               rw [M.coe_subobject_frobenius]
               exact (LabeledFilteredPhiModule.isPhiNStable_iff.mp (hU j.castSucc)).1 x.1 hx,
             fun x hx ↦ by
               change (S₁.monodromy x : D) ∈ U j.castSucc
               rw [M.coe_subobject_monodromy]
               exact (LabeledFilteredPhiModule.isPhiNStable_iff.mp (hU j.castSucc)).2 x.1 hx⟩
          let Q := S₁.quotient U₀' hU₀'
          let Φ₀ := (S₀.linearizedFrobenius 1 (pow_one _)).toLinearMap
          let Φ₁ := (S₁.linearizedFrobenius 1 (pow_one _)).toLinearMap
          let ΦQ := (Q.linearizedFrobenius 1 (pow_one _)).toLinearMap
          have hcomm1 : Φ₁ ∘ₗ ι = ι ∘ₗ Φ₀ := LinearMap.ext fun x ↦ Subtype.ext (by
            dsimp only [Φ₁, Φ₀, ι]
            rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion,
              M.coe_subobject_linearizedFrobenius, M.coe_subobject_linearizedFrobenius]
            rfl)
          have hcomm2 : π ∘ₗ Φ₁ = ΦQ ∘ₗ π := LinearMap.ext fun x ↦ by
            dsimp only [ΦQ, Φ₁, Q, S₁]
            rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.coe_toLinearMap, LabeledFilteredPhiModule.linearizedFrobenius_apply,
              LabeledFilteredPhiModule.linearizedFrobenius_apply,
              LabeledFilteredPhiModule.semilinearPow_succ _ 0,
              LabeledFilteredPhiModule.semilinearPow_succ _ 0,
              LabeledFilteredPhiModule.semilinearPow_zero,
              LabeledFilteredPhiModule.semilinearPow_zero]
            exact (S₁.quotient_frobenius_mk U₀' hU₀' x).symm
          have hex : Exact ι π := fun x ↦ by
            simp [ι, π, Submodule.Quotient.mk_eq_zero, U₀', Set.mem_range, Subtype.ext_iff]
          have hmul := LinearMap.charpoly_eq_mul_of_exact (Submodule.inclusion_injective hle)
            U₀'.mkQ_surjective hex hcomm1 hcomm2
          have hdimQ : finrank K₀ (↥(U j.succ) ⧸ U₀') = 1 := by
            have hq := Submodule.finrank_quotient_add_finrank U₀'
            have heq : finrank K₀ ↥U₀' = finrank K₀ ↥(U j.castSucc) :=
              (comapSubtypeEquivOfLe hle).finrank_eq
            have hs := hstep j
            omega
          have hspQ : ΦQ.charpoly.Splits :=
            Polynomial.Splits.of_natDegree_le_one (by rw [LinearMap.charpoly_natDegree, hdimQ])
          have hdegQ : ΦQ.charpoly.natDegree = 1 := by rw [LinearMap.charpoly_natDegree, hdimQ]
          obtain ⟨α, hα_rt⟩ : ∃ α : K₀, ΦQ.charpoly.roots = {α} :=
            Multiset.card_eq_one.mp (by rw [← hspQ.natDegree_eq_card_roots, hdegQ])
          have hvα : v.intVal α = s j := by
            have hdetQ : ΦQ.det = α := by
              rw [Module.End.det_eq_prod_roots_charpoly_of_splits hspQ, hα_rt,
                Multiset.prod_singleton]
            have hnewt_add : S₁.frobenius.newtonEndpoint v =
                S₀.frobenius.newtonEndpoint v + Q.frobenius.newtonEndpoint v :=
              LinearEquiv.newtonEndpoint_eq_add_of_exact hv_sig (Submodule.inclusion_injective hle)
                U₀'.mkQ_surjective hex (fun x ↦ Subtype.ext (by
                  rw [Submodule.coe_inclusion, M.coe_subobject_frobenius,
                    M.coe_subobject_frobenius]
                  rfl)) fun x ↦ (S₁.quotient_frobenius_mk U₀' hU₀' x).symm
            have hnewt_Q : Q.frobenius.newtonEndpoint v = v.intVal α := by
              let Q' : _root_.FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K₀
                  (↥(U j.succ) ⧸ U₀') :=
                { frobenius := Q.frobenius, monodromy := Q.monodromy,
                  filtration := stepZFiltration K₀ (K₀ ⊗[K₀] (↥(U j.succ) ⧸ U₀')) 0,
                  monodromy_nilpotent := Q.monodromy_nilpotent,
                  monodromy_frobenius := Q.monodromy_frobenius,
                  filtration_exhaustiveSeparatedDecreasing :=
                    isExhaustiveSeparatedDecreasing_stepZFiltration 0 }
              have h1 := PaperLib.FilteredPhiNModule.intVal_det_linearizedFrobenius Q' 1
                (pow_one _) hv_sig
              have hΦ_eq : (PaperLib.FilteredPhiNModule.linearizedFrobenius Q' 1
                  (pow_one _)).toLinearMap = ΦQ := by
                apply LinearMap.ext; intro x
                dsimp only [ΦQ]
                rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
                  PaperLib.FilteredPhiNModule.linearizedFrobenius_apply,
                  LabeledFilteredPhiModule.linearizedFrobenius_apply,
                  PaperLib.FilteredPhiNModule.semilinearPow_succ,
                  PaperLib.FilteredPhiNModule.semilinearPow_zero,
                  LabeledFilteredPhiModule.semilinearPow_succ,
                  LabeledFilteredPhiModule.semilinearPow_zero]
              rw [_root_.FilteredPhiNModule.newtonEndpoint_def, Nat.cast_one, one_mul, hΦ_eq,
                hdetQ] at h1
              exact h1.symm
            change v.intVal α = S₁.frobenius.newtonEndpoint v - S₀.frobenius.newtonEndpoint v
            omega
          have hne_mul : Φ₀.charpoly * ΦQ.charpoly ≠ 0 := by
            rw [← hmul]; exact Φ₁.charpoly_monic.ne_zero
          have ih₀ : Φ₀.charpoly.roots.map (fun α : K₀ ↦ (v.intVal α : ℚ)) =
              (List.ofFn fun r : Fin k ↦
                (s ⟨r.1, lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt j.2))⟩ : ℚ) :
                Multiset ℚ) :=
            ih (Nat.lt_succ_of_lt j.2)
          change Φ₁.charpoly.roots.map (fun α : K₀ ↦ (v.intVal α : ℚ)) =
            (List.ofFn fun r : Fin (k + 1) ↦
              (s ⟨r.1, lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp hm)⟩ : ℚ) : Multiset ℚ)
          rw [hmul, Polynomial.roots_mul hne_mul, Multiset.map_add,
            ih₀, hα_rt, Multiset.map_singleton, hvα,
            List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_singleton (s j : ℚ),
            ← Multiset.coe_add]
          rfl
      let e : ↥(U (Fin.last n)) ≃ₗ[K₀] D := (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
      have hchar : (M.linearizedFrobenius 1 (pow_one _)).toLinearMap.charpoly =
          ((M.subobject (U (Fin.last n)) (hU (Fin.last n))).linearizedFrobenius 1
            (pow_one _)).toLinearMap.charpoly := by
        let b := finBasis K₀ ↥(U (Fin.last n))
        rw [← charpoly_toMatrix _ (b.map e), ← charpoly_toMatrix _ b]
        congr 1; ext i j
        rw [toMatrix_apply, toMatrix_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.coe_toLinearMap, Module.Basis.map_apply, Module.Basis.map_repr]
        simp only [LinearEquiv.trans_apply]
        refine congrArg (fun x ↦ b.repr x i) ?_
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        change M.linearizedFrobenius 1 (pow_one _) (b j : D) =
          ((M.subobject (U (Fin.last n)) (hU (Fin.last n))).linearizedFrobenius 1
            (pow_one _) (b j) : D)
        rw [M.coe_subobject_linearizedFrobenius]
      have hrn := hrec_p n (Nat.lt_succ_self n)
      change ((M.subobject (U (Fin.last n)) (hU (Fin.last n))).linearizedFrobenius 1
          (pow_one _)).toLinearMap.charpoly.roots.map (fun α : K₀ ↦ (v.intVal α : ℚ)) =
        (List.ofFn fun j : Fin n ↦ (s j : ℚ) : Multiset ℚ) at hrn
      rw [hchar]
      exact hrn
    have hν_eq (r : Fin n) : M.linearizedNewtonSlopes 1 (pow_one _) v hsplit r = (s r : ℚ) := by
      have hlist : ((M.linearizedFrobenius 1 (pow_one _)).toLinearMap.charpoly.roots.map
          fun α : K₀ ↦ (v.intVal α : ℚ)).sort (· ≤ ·) =
          List.ofFn fun j : Fin n ↦ (s j : ℚ) := by
        rw [hcp_s]
        exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))).eq_of_pairwise'
          (Multiset.pairwise_sort _ (· ≤ ·))
          (List.pairwise_ofFn.mpr fun _ _ h ↦ Int.cast_le.mpr (hs_mono h.le))
      simp only [LabeledFilteredPhiModule.linearizedNewtonSlopes_def, Nat.cast_one, div_one,
        hlist, List.getElem_ofFn]
    intro r
    rw [havg_eq, h_eq_s, hν_eq]
  · rintro ⟨hsplit, hord⟩
    obtain ⟨U, hU, h0, htop, hmono, hU_wa, hstep, hmin⟩ :=
      hasWeaklyAdmissibleFlagWithHodgeJumps_of_isOrdinary_of_strictMono M 1 one_pos (pow_one _)
        hcard hv_sig hv hWA hsplit hstrict_avg hord
    refine ⟨U, hU, h0, htop, hmono, hU_wa, hstep, fun i j hij ↦ ?_⟩
    have hle_step (k : Fin (finrank K₀ D)) :
        (M.subobject (U k.succ) (hU k.succ)).frobenius.newtonEndpoint v -
        (M.subobject (U k.castSucc) (hU k.castSucc)).frobenius.newtonEndpoint v =
        M.hodgeSlopesAtTau τ₀ k := by
      have h1 := (LabeledFilteredPhiModule.isWeaklyAdmissible_iff.mp (hU_wa k.succ)).1
      have h0' := (LabeledFilteredPhiModule.isWeaklyAdmissible_iff.mp (hU_wa k.castSucc)).1
      rw [LabeledFilteredPhiModule.totalHodgeEndpoint_def,
        LabeledFilteredPhiModule.totalNewtonEndpoint_def, hcard, Fintype.sum_unique,
        Nat.cast_one, one_mul, hτ_eq default] at h1 h0'
      rw [hmin τ₀ k.succ] at h1
      rw [hmin τ₀ k.castSucc] at h0'
      have hdim := finrank_flag_step U h0 hstep
      have hs1 : ∑ r : Fin (finrank K₀ (U k.succ)),
          M.hodgeSlopesAtTau τ₀ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩ =
          ∑ r : Fin (k.1 + 1), M.hodgeSlopesAtTau τ₀ ⟨r.1, lt_of_lt_of_le r.2 k.2⟩ :=
        sum_fin_eq (hdim k.succ) _ _ fun _ ↦ rfl
      have hs0 : ∑ r : Fin (finrank K₀ (U k.castSucc)),
          M.hodgeSlopesAtTau τ₀ ⟨r.1, lt_of_lt_of_le r.2 (finrank_le _)⟩ =
          ∑ r : Fin k.1, M.hodgeSlopesAtTau τ₀ ⟨r.1, lt_of_lt_of_le r.2 k.2.le⟩ :=
        sum_fin_eq (hdim k.castSucc) _ _ fun _ ↦ rfl
      rw [hs1, Fin.sum_univ_castSucc] at h1
      rw [hs0] at h0'
      have hsum_eq : (∑ x : Fin k.1, M.hodgeSlopesAtTau τ₀ ⟨x.1, lt_of_lt_of_le x.2 k.2.le⟩) =
          ∑ x : Fin k.1, M.hodgeSlopesAtTau τ₀ ⟨(x.castSucc).1, lt_of_lt_of_le x.castSucc.2 k.2⟩ :=
        rfl
      have hlast : (⟨(Fin.last k.1).1, lt_of_lt_of_le (Fin.last k.1).2 k.2⟩ :
          Fin (finrank K₀ D)) = k := Fin.ext rfl
      rw [hlast] at h1
      omega
    dsimp only
    rw [hle_step i, hle_step j]
    exact hreg.monotone hij

end OrdinarityTheory
end PaperLib.PadicHodge
