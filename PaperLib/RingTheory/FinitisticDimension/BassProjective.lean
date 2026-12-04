module

public import PaperLib.RingTheory.FinitisticDimension.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic

import PaperLib.RingTheory.CohenMacaulay.PerfectModule
import PaperLib.RingTheory.FinitisticDimension.FlatGluing
import PaperLib.RingTheory.FinitisticDimension.Noetherian
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Localization
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Bass's Projective Finitistic Dimension Lower Bound for Noetherian Rings

This module proves Bass's height realization theorem and resulting Krull-dimension lower bound for
the big finitistic projective dimension of commutative Noetherian rings:

1. **Height realization (`ModuleCat.exists_projectiveDimension_eq_height`)**: over any `v`-small
   commutative Noetherian ring `T` and prime ideal `p` of finite height `e : ℕ`, there exists a
   `T`-module `M : ModuleCat.{v} T` with `projectiveDimension M = e`.
2. **Bass's lower bound (`Ring.ringKrullDim_le_finitisticProjectiveDimension`)**: for every
   `v`-small commutative Noetherian ring `T`,
   `ringKrullDim T ≤ Ring.finitisticProjectiveDimension.{v} T`.
3. **Non-vacuity witness**: `Ring.one_le_finitisticProjectiveDimension_int` certifies
   `1 ≤ FPD(ℤ)` directly from Bass's lower bound.

(Combined with the Raynaud–Gruson upper bound in
`PaperLib.RingTheory.FinitisticDimension.RaynaudGruson`, this yields the full equality
`FPD(T) = ringKrullDim T` for commutative Noetherian rings.)

## Main declarations

* `ModuleCat.exists_projectiveDimension_eq_height`: for every prime ideal `p` of height `e : ℕ`
  in a `v`-small commutative Noetherian ring `T`, constructs a `T`-module of projective dimension
  exactly `e`.
* `Ring.ringKrullDim_le_finitisticProjectiveDimension`: Bass's lower bound
  `ringKrullDim T ≤ Ring.finitisticProjectiveDimension.{v} T` for every `v`-small commutative
  Noetherian ring `T`.
* `Ring.one_le_finitisticProjectiveDimension_int`: non-vacuity witness `1 ≤ FPD(ℤ)`.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Abelian IsLocalRing RingTheory.Sequence Pointwise

/-! ### 1. Bass's projective finitistic dimension lower bound -/

section BassLowerBound

open Polynomial

/-- Over a local ring `R`, if `s ∈ maximalIdeal R` has image outside the nilradical of `R ⧸ I`,
then `Ext¹_R(Localization.Away s, R ⧸ I ⊕^ℕ)` is nontrivial. -/
private lemma nontrivial_ext_one_localizationAway_finsupp {R : Type u} [CommRing R] [IsLocalRing R]
    {s : R} (hs : s ∈ maximalIdeal R) {I : Ideal R}
    (hpow : ∀ k : ℕ, s ^ k ∉ I) :
    Nontrivial (Ext (ModuleCat.of R (Localization.Away s))
      (ModuleCat.of R (ℕ →₀ (R ⧸ I))) 1) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  let C := R ⧸ I
  have : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    hpow 0 (htop ▸ Submodule.mem_top)
  have : IsLocalRing C := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hsC : Ideal.Quotient.mk I s ∈ maximalIdeal C := by
    by_contra hnot
    have hu : IsUnit (Ideal.Quotient.mk I s) := notMem_maximalIdeal.mp hnot
    exact notMem_maximalIdeal.mpr ((isUnit_map_iff (Ideal.Quotient.mk I) s).mp hu) hs
  let W := ModuleCat.of R (ℕ →₀ C)
  let g_lin : R[X] →ₗ[R] (ℕ →₀ C) :=
    { toFun := fun P ↦ Finsupp.onFinset P.support (fun n ↦ Ideal.Quotient.mk I (P.coeff n))
        fun n hn ↦ Polynomial.mem_support_iff.mpr fun h0 ↦ hn (by rw [h0, map_zero])
      map_add' := fun P Q ↦ by
        ext n; simp [Finsupp.onFinset_apply, map_add]
      map_smul' := fun r P ↦ by
        ext n
        simp [Finsupp.onFinset_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul] }
  have hg_X (n : ℕ) : g_lin (X ^ n) = Finsupp.single n (1 : C) := by
    ext m
    change Ideal.Quotient.mk I ((X ^ n : R[X]).coeff m) = Finsupp.single n (1 : C) m
    rw [Polynomial.coeff_X_pow, Finsupp.single_apply]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  have hSE := TauCeti.awayPresentation_shortExact s
  let ψ : (TauCeti.awayPresentation s).X₁ ⟶ W :=
    eqToHom (TauCeti.awayPresentation_X₁ s) ≫ ModuleCat.ofHom g_lin
  have hex0 : ∀ x : Ext (TauCeti.awayPresentation s).X₃ W 1, x = 0 := by
    rw [TauCeti.awayPresentation_X₃ s]
    exact fun x ↦ hsub.elim x 0
  obtain ⟨h_hom, hh⟩ := hSE.exists_f_comp_eq_of_ext_eq_zero hex0 ψ
  let h_lin : R[X] →ₗ[R] (ℕ →₀ C) :=
    (eqToHom (TauCeti.awayPresentation_X₂ s).symm ≫ h_hom).hom
  have hrel (n : ℕ) : s • h_lin (X ^ (n + 1)) - h_lin (X ^ n) = Finsupp.single n (1 : C) := by
    have hmor : ModuleCat.ofHom (LinearMap.mulLeft R (Polynomial.C s * X - 1)) ≫
        (eqToHom (TauCeti.awayPresentation_X₂ s).symm ≫ h_hom) = ModuleCat.ofHom g_lin := by
      have h1 : eqToHom (TauCeti.awayPresentation_X₁ s).symm ≫ (TauCeti.awayPresentation s).f ≫
          h_hom = ModuleCat.ofHom g_lin := by
        rw [hh]; simp [ψ, ← Category.assoc]
      rw [TauCeti.awayPresentation_f s] at h1
      simpa [Category.assoc] using h1
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hmor) (X ^ n)
    change h_lin ((Polynomial.C s * X - 1) * X ^ n) = g_lin (X ^ n) at h1
    have hmul : (Polynomial.C s * X - 1 : R[X]) * X ^ n = s • X ^ (n + 1) - X ^ n := by
      rw [sub_mul, one_mul, mul_assoc, ← pow_succ', Polynomial.smul_eq_C_mul]
    rw [hmul, map_sub, map_smul, hg_X] at h1
    exact h1
  have hsum (k : ℕ) :
      h_lin 1 + ∑ i ∈ Finset.range k, s ^ i • Finsupp.single i (1 : C) =
        s ^ k • h_lin (X ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, ← hrel k, smul_sub, smul_smul, ← pow_succ]
      abel
  let K : ℕ := (h_lin 1).support.sup _root_.id + 1
  have hK0 : h_lin 1 K = 0 := by
    by_contra hne
    have hle := Finset.le_sup (f := _root_.id) (Finsupp.mem_support_iff.mpr hne)
    change K ≤ (h_lin 1).support.sup _root_.id at hle
    omega
  have heval := congrArg (fun f : ℕ →₀ C ↦ f K) (hsum (K + 1))
  have hsum_eval : ∀ m : ℕ, (∑ i ∈ Finset.range m, s ^ i • Finsupp.single i (1 : C)) K =
      if K < m then s ^ K • (1 : C) else 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finsupp.add_apply, ihm, Finsupp.smul_apply, Finsupp.single_apply]
      by_cases hKm : K < m
      · have hne : m ≠ K := by omega
        simp [hKm, Nat.lt_succ_of_lt hKm, hne]
      · by_cases heq : m = K
        · subst heq; simp
        · have hlt2 : ¬ K < m + 1 := by omega
          simp [hKm, heq, hlt2]
  rw [Finsupp.add_apply, hK0, zero_add, hsum_eval (K + 1), Finsupp.smul_apply] at heval
  simp only [Nat.lt_succ_self, ↓reduceIte] at heval
  have heqC : Ideal.Quotient.mk I (s ^ K) * (1 - Ideal.Quotient.mk I s * h_lin (X ^ (K + 1)) K) =
      0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, ← pow_succ]
    refine sub_eq_zero.mpr ?_
    simpa [C, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using heval
  have huC : IsUnit (1 - Ideal.Quotient.mk I s * h_lin (X ^ (K + 1)) K) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).mp (Ideal.mul_mem_right _ _ hsC))
  have hsK0 : Ideal.Quotient.mk I (s ^ K) = 0 := huC.mul_left_eq_zero.mp heqC
  exact hpow K (Ideal.Quotient.eq_zero_iff_mem.mp hsK0)

/-- Contravariant `Ext` shifting along a weakly regular sequence annihilating the target `W`:
if `Ext^k_R(U, W)` is nontrivial and `rs` is weakly `U`-regular with `rs ⊆ Ann_R(W)`, then
`Ext^{k + rs.length}_R(U ⧸ Ideal.ofList rs • ⊤, W)` is nontrivial. -/
private lemma nontrivial_ext_quotient_ofList_of_isWeaklyRegular {R : Type u} [CommRing R] :
    ∀ {n : ℕ} {rs : List R} (_ : rs.length = n) (U W : ModuleCat.{u} R) (k : ℕ),
      RingTheory.Sequence.IsWeaklyRegular U rs →
      (∀ r ∈ rs, r ∈ Module.annihilator R W) →
      Nontrivial (Ext U W k) →
      Nontrivial (Ext (ModuleCat.of R (U ⧸ Ideal.ofList rs • (⊤ : Submodule R U))) W (k + n)) := by
  intro n
  induction n with
  | zero =>
    intro rs hlen U W k _ _ hExt
    rw [List.length_eq_zero_iff.mp hlen]
    let e0 : ModuleCat.of R (U ⧸ Ideal.ofList ([] : List R) • (⊤ : Submodule R U)) ≅ U :=
      (Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])).toModuleIso
    exact (TauCeti.extAddEquivOfIso e0 (Iso.refl W) (k + 0)).toEquiv.nontrivial_congr.mpr
      (by simpa using hExt)
  | succ n ih =>
    intro rs hlen U W k hreg hann hExt
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      have hlen' : rs.length = n := by simpa using hlen
      obtain ⟨hr_reg, hrs_reg⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff U r rs).mp hreg
      have hrW : r ∈ Module.annihilator R W := hann r (List.mem_cons_self)
      obtain ⟨e₀, he₀⟩ := exists_ne (0 : Ext U W k)
      have hSE := hr_reg.smulShortComplex_shortExact
      let e₁ : Ext (ModuleCat.of R (QuotSMulTop r U)) W (k + 1) :=
        hSE.extClass.comp e₀ (add_comm 1 k)
      have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
        obtain ⟨e₂, he₂⟩ := Ext.contravariant_sequence_exact₁ hSE W e₀ (add_comm 1 k) h0
        simp only [ModuleCat.smulShortComplex] at e₂ he₂
        rw [ModuleCat.lsmul_eq_smul_id, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp] at he₂
        exact he₀ (he₂.symm.trans (Ext.smul_eq_zero_of_mem_annihilator_right hrW e₂))
      have hExt1 : Nontrivial (Ext (ModuleCat.of R (QuotSMulTop r U)) W (k + 1)) :=
        ⟨⟨e₁, 0, he₁_ne⟩⟩
      have hstep := ih hlen' (ModuleCat.of R (QuotSMulTop r U)) W (k + 1) hrs_reg
        (fun a ha ↦ hann a (List.mem_cons_of_mem r ha)) hExt1
      let I₁ : Submodule R U := r • (⊤ : Submodule R U)
      let I₂ : Submodule R (U ⧸ I₁) := Ideal.ofList rs • (⊤ : Submodule R (U ⧸ I₁))
      have hsup : I₁ ⊔ Ideal.ofList rs • (⊤ : Submodule R U) =
          Ideal.ofList (r :: rs) • (⊤ : Submodule R U) := by
        rw [show I₁ = Ideal.span {r} • (⊤ : Submodule R U) by
          simp [I₁, ← Submodule.ideal_span_singleton_smul],
          ← Submodule.sup_smul, Ideal.ofList_cons]
      have hI₁_mkQ : Submodule.map I₁.mkQ I₁ = ⊥ :=
        eq_bot_iff.mpr fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
          exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero I₁).mpr hx)
      have hmap : I₂ = (Ideal.ofList (r :: rs) • (⊤ : Submodule R U)).map I₁.mkQ := by
        rw [← hsup, Submodule.map_sup, hI₁_mkQ, bot_sup_eq,
          Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      let eQuot : ((U ⧸ I₁) ⧸ I₂) ≃ₗ[R] (U ⧸ Ideal.ofList (r :: rs) • (⊤ : Submodule R U)) :=
        (Submodule.quotEquivOfEq I₂ _ hmap).trans
          (Submodule.quotientQuotientEquivQuotient I₁ _ (by rw [← hsup]; exact le_sup_left))
      have hExt2 : Nontrivial (Ext
          (ModuleCat.of R (U ⧸ Ideal.ofList (r :: rs) • (⊤ : Submodule R U))) W (k + 1 + n)) :=
        (TauCeti.extAddEquivOfIso eQuot.toModuleIso (Iso.refl W)
          (k + 1 + n)).toEquiv.nontrivial_congr.mp hstep
      rwa [Nat.add_right_comm k 1 n] at hExt2

/-- Scaling each term of a weakly regular sequence by a unit preserves weak regularity. -/
private lemma isWeaklyRegular_of_unit_mul {R : Type u} [CommRing R] :
    ∀ {M : Type u} [AddCommGroup M] [Module R M] {rs rs' : List R}
      (hlen : rs.length = rs'.length),
      (∀ i : Fin rs.length, ∃ u : Rˣ, rs'[i.1]'(hlen ▸ i.2) = (u : R) * rs[i.1]) →
      RingTheory.Sequence.IsWeaklyRegular M rs →
      RingTheory.Sequence.IsWeaklyRegular M rs' := by
  intro M _ _ rs
  induction rs generalizing M with
  | nil =>
    intro rs' hlen _ _
    have hnil : rs' = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst hnil; exact RingTheory.Sequence.IsWeaklyRegular.nil R M
  | cons r rs ih =>
    intro rs' hlen hu hreg
    cases rs' with
    | nil => simp at hlen
    | cons r' rs' =>
      obtain ⟨hr_reg, hrs_reg⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff M r rs).mp hreg
      obtain ⟨u, hu0⟩ := hu ⟨0, Nat.succ_pos _⟩
      have hu0' : r' = (u : R) * r := hu0
      have hr'_reg : IsSMulRegular M r' := by
        rw [hu0']; intro a b hab; apply hr_reg
        have h1 := congrArg (((u⁻¹ : Rˣ) : R) • ·) hab
        simpa [← mul_smul, ← mul_assoc] using h1
      have hsub_eq : r • (⊤ : Submodule R M) = r' • (⊤ : Submodule R M) := by
        rw [hu0', mul_smul]
        refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · obtain ⟨m, -, rfl⟩ := Set.mem_smul_set.mp hx
          exact Set.mem_smul_set.mpr ⟨((u⁻¹ : Rˣ) : R) • (r • m),
            Set.mem_smul_set.mpr ⟨((u⁻¹ : Rˣ) : R) • m, Submodule.mem_top, smul_comm _ _ _⟩,
            by simp [← mul_smul]⟩
        · obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
          obtain ⟨m, -, rfl⟩ := Set.mem_smul_set.mp hy
          exact Set.mem_smul_set.mpr ⟨(u : R) • m, Submodule.mem_top, smul_comm _ _ _⟩
      let eQ : QuotSMulTop r M ≃ₗ[R] QuotSMulTop r' M := Submodule.quotEquivOfEq _ _ hsub_eq
      refine (RingTheory.Sequence.isWeaklyRegular_cons_iff M r' rs').mpr ⟨hr'_reg, ?_⟩
      exact ih (by simpa using hlen) (fun i ↦ hu ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
        ((eQ.isWeaklyRegular_congr rs).mp hrs_reg)

/-- Localization of a cyclic quotient `A ⧸ I` at a submonoid `S : Submonoid A` identifies with
`B ⧸ I.map (algebraMap A B)` whenever `IsLocalization S B`. -/
private lemma isLocalizedModule_quotient_liftQ {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] (S : Submonoid A) [IsLocalization S B] (I : Ideal A) :
    IsLocalizedModule S (Submodule.liftQ I
      (((Ideal.map (algebraMap A B) I).mkQ.restrictScalars A).comp (Algebra.linearMap A B))
      fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_map_of_mem _ hx)) := by
  refine ⟨fun s ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · rw [Module.End.isUnit_iff]
    have hu : IsUnit (algebraMap A B (s : A)) := IsLocalization.map_units B s
    exact ⟨fun a b hab ↦ by
        have hab' : algebraMap A B (s : A) • a = algebraMap A B (s : A) • b := by
          simpa [algebraMap_smul B] using hab
        have h1 := congrArg ((↑hu.unit⁻¹ : B) • ·) hab'
        rw [← mul_smul, ← mul_smul, hu.val_inv_mul, one_smul, one_smul] at h1
        exact h1,
      fun b ↦ ⟨(↑hu.unit⁻¹ : B) • b, by
        change (s : A) • ((↑hu.unit⁻¹ : B) • b) = b
        rw [← algebraMap_smul B, ← mul_smul, hu.mul_val_inv, one_smul]⟩⟩
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S u
    refine ⟨⟨Submodule.Quotient.mk a, s⟩, ?_⟩
    change (s : A) • Submodule.Quotient.mk (p := Ideal.map (algebraMap A B) I) u =
      Submodule.Quotient.mk (algebraMap A B a)
    rw [← algebraMap_smul B, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm, has]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : algebraMap A B (a - b) ∈ I.map (algebraMap A B) := by
      rw [map_sub]; exact (Ideal.Quotient.eq_zero_iff_mem).mp (sub_eq_zero.mpr hxy)
    obtain ⟨⟨⟨c, hcI⟩, t⟩, hceq⟩ := (IsLocalization.mem_map_algebraMap_iff S B).mp hmem
    have hceq' : algebraMap A B ((a - b) * (t : A)) = algebraMap A B c := by
      simpa [map_mul] using hceq
    obtain ⟨u, hueq⟩ := (IsLocalization.eq_iff_exists S B).mp hceq'
    refine ⟨u * t, ?_⟩
    change ((u * t : S) : A) • Ideal.Quotient.mk I a = ((u * t : S) : A) • Ideal.Quotient.mk I b
    rw [← sub_eq_zero, ← smul_sub]
    refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
    have heq : (u : A) * (t : A) * (a - b) = (u : A) * c := by linear_combination hueq
    simpa [Algebra.smul_def, Submonoid.coe_mul, heq] using Ideal.mul_mem_left I (u : A) hcI

/-- If `as : List T` is weakly regular after localizing at a prime `q`, and every associated prime
`P` of `T ⧸ Ideal.ofList (as.take i)` (for `i < as.length`) avoiding `s` satisfies `P ≤ q`, then
`as` is already weakly regular on `Localization.Away s`. -/
private lemma isWeaklyRegular_localizationAway_of_atPrime {T : Type u} [CommRing T]
    [IsNoetherianRing T] {q : Ideal T} [q.IsPrime] {as : List T} {s : T}
    (has_reg_q : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime q)
      (as.map (algebraMap T (Localization.AtPrime q))))
    (hs_avoid : ∀ i < as.length,
      ∀ P ∈ associatedPrimes T (T ⧸ Ideal.ofList (as.take i)), s ∉ P → P ≤ q) :
    RingTheory.Sequence.IsWeaklyRegular (Localization.Away s)
      (as.map (algebraMap T (Localization.Away s))) := by
  let Tq := Localization.AtPrime q
  let Ts := Localization.Away s
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  have hi' : i < as.length := by simpa using hi
  let Ii : Ideal T := Ideal.ofList (as.take i)
  let N₀ := T ⧸ Ii
  have hsub_eq : Ideal.ofList ((as.map (algebraMap T Ts)).take i) • (⊤ : Submodule Ts Ts) =
      Ii.map (algebraMap T Ts) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, Ideal.map_ofList]
  have hreg_q_i :=
    (RingTheory.Sequence.isWeaklyRegular_iff Tq _).mp has_reg_q i (by simpa using hi')
  have hreg_loc : IsSMulRegular (LocalizedModule (Submonoid.powers s) N₀)
      (algebraMap T Ts as[i]) := by_contra fun hnot ↦ by
    have hmem : algebraMap T Ts as[i] ∈
        ⋃ Q ∈ associatedPrimes Ts (LocalizedModule (Submonoid.powers s) N₀), (Q : Set Ts) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]; exact hnot
    obtain ⟨Q', hQ'ass, hasQ'⟩ := Set.mem_iUnion₂.mp hmem
    let P := Q'.comap (algebraMap T Ts)
    open Module.associatedPrimes in
    have hP_ass : P ∈ associatedPrimes T N₀ :=
      comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
        (Submonoid.powers s) (LocalizedModule.mkLinearMap (Submonoid.powers s) N₀)
        Q' hQ'ass (IsNoetherian.noetherian _)
    have hs_notP : s ∉ P := fun hsP ↦ hQ'ass.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem Q' hsP (IsLocalization.Away.algebraMap_isUnit s))
    have hPle_q : P ≤ q := hs_avoid i hi' P hP_ass hs_notP
    obtain ⟨_, m, hPeq⟩ := isAssociatedPrime_iff.mp hP_ass
    have hm_ann (r : T) : r • m = 0 ↔ r ∈ P := by
      rw [hPeq, Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective m
    let xq : Tq ⧸ Ideal.ofList ((as.map (algebraMap T Tq)).take i) • (⊤ : Submodule Tq Tq) :=
      Submodule.Quotient.mk (algebraMap T Tq a₀)
    have hxq_ne : xq ≠ 0 := fun hx0 ↦ by
      have hmemIi : algebraMap T Tq a₀ ∈ Ii.map (algebraMap T Tq) := by
        have := (Submodule.Quotient.mk_eq_zero _).mp hx0
        rwa [Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, ← Ideal.map_ofList] at this
      obtain ⟨⟨⟨b, hbIi⟩, t_sub⟩, hteq⟩ :=
        (IsLocalization.mem_map_algebraMap_iff q.primeCompl Tq).mp hmemIi
      have hteq' : algebraMap T Tq (a₀ * (t_sub : T)) = algebraMap T Tq b := by
        simpa [map_mul] using hteq
      obtain ⟨u_sub, hueq⟩ := (IsLocalization.eq_iff_exists q.primeCompl Tq).mp hteq'
      have hut_mem : (u_sub : T) * (t_sub : T) ∈ P := (hm_ann _).mp <| by
        have h1 : ((u_sub : T) * (t_sub : T)) * a₀ = (u_sub : T) * b := by
          linear_combination hueq
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr
          (by simpa [Algebra.smul_def, h1] using Ideal.mul_mem_left Ii (u_sub : T) hbIi)
      exact q.primeCompl.mul_mem u_sub.2 t_sub.2 (hPle_q hut_mem)
    have has_kill : algebraMap T Tq as[i] • xq = 0 := by
      have h0 : as[i] • (Ideal.Quotient.mk Ii a₀) = 0 := (hm_ann as[i]).mpr hasQ'
      have ha_mem : as[i] * a₀ ∈ Ii := (Ideal.Quotient.eq_zero_iff_mem).mp
        (by rwa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at h0)
      have hsmul_xq : algebraMap T Tq as[i] • xq =
          Submodule.Quotient.mk (algebraMap T Tq (as[i] * a₀)) := by
        change Submodule.Quotient.mk (algebraMap T Tq as[i] * algebraMap T Tq a₀) = _
        rw [← RingHom.map_mul]
      rw [hsmul_xq, Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top,
        ← List.map_take, ← Ideal.map_ofList]
      exact Ideal.mem_map_of_mem _ ha_mem
    exact hxq_ne (hreg_q_i (by simpa [List.getElem_map] using has_kill))
  let g_s := Submodule.liftQ Ii
    (((Ideal.map (algebraMap T Ts) Ii).mkQ.restrictScalars T).comp (Algebra.linearMap T Ts))
    fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_map_of_mem _ hx)
  have := isLocalizedModule_quotient_liftQ (B := Ts) (Submonoid.powers s) Ii
  let eLoc : LocalizedModule (Submonoid.powers s) N₀ ≃ₗ[Ts]
      (Ts ⧸ Ideal.ofList ((as.map (algebraMap T Ts)).take i) • (⊤ : Submodule Ts Ts)) :=
    ((IsLocalizedModule.linearEquiv (Submonoid.powers s)
      (LocalizedModule.mkLinearMap (Submonoid.powers s) N₀) g_s).extendScalarsOfIsLocalization
      (Submonoid.powers s) Ts).trans (Submodule.quotEquivOfEq _ _ hsub_eq.symm)
  simpa [List.getElem_map] using (eLoc.isSMulRegular_congr _).mp hreg_loc

/-- Canonical ring homomorphism `Localization.Away s →+* Localization.Away (algebraMap A B s)`
induced by an `A`-algebra `B`. -/
private noncomputable def localizationAwayToAway {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (s : A) :
    Localization.Away s →+* Localization.Away (algebraMap A B s) :=
  IsLocalization.lift (M := Submonoid.powers s)
    (g := (algebraMap B (Localization.Away (algebraMap A B s))).comp (algebraMap A B))
    fun ⟨_, ⟨n, rfl⟩⟩ ↦ by
      rw [RingHom.comp_apply, map_pow, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (algebraMap A B s)).pow n

/-- `localizationAwayToAway s` commutes with the canonical `algebraMap`s. -/
private lemma localizationAwayToAway_algebraMap {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (s a : A) :
    localizationAwayToAway (B := B) s (algebraMap A (Localization.Away s) a) =
      algebraMap B (Localization.Away (algebraMap A B s)) (algebraMap A B a) := by
  simp [localizationAwayToAway, IsLocalization.lift_eq]

/-- If `B` is the localization of `A` at a submonoid `S`, then
`Localization.Away (algebraMap A B s)` is the localization of `Localization.Away s` at
`Submonoid.map (algebraMap A (Localization.Away s)) S`. -/
private lemma isLocalization_awayToAway {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] (S : Submonoid A) [IsLocalization S B] (s : A) :
    @IsLocalization (Localization.Away s) _
      (Submonoid.map (algebraMap A (Localization.Away s)) S)
      (Localization.Away (algebraMap A B s)) _ (localizationAwayToAway (B := B) s).toAlgebra := by
  let _ : Algebra (Localization.Away s) (Localization.Away (algebraMap A B s)) :=
    (localizationAwayToAway (B := B) s).toAlgebra
  let s' : B := algebraMap A B s
  let f : Localization.Away s →+* Localization.Away s' := localizationAwayToAway (B := B) s
  have hf_map (a : A) : f (algebraMap A (Localization.Away s) a) =
      algebraMap B (Localization.Away s') (algebraMap A B a) :=
    localizationAwayToAway_algebraMap (B := B) s a
  refine ⟨fun ⟨_, ⟨t, ht, rfl⟩⟩ ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · change IsUnit (f (algebraMap A (Localization.Away s) t))
    rw [hf_map]
    exact (IsLocalization.map_units B ⟨t, ht⟩).map _
  · obtain ⟨k, x', hx'⟩ := IsLocalization.Away.surj s' z
    obtain ⟨⟨a, ⟨t, ht⟩⟩, hta⟩ := IsLocalization.surj S x'
    let sk : Submonoid.powers s := ⟨s ^ k, ⟨k, rfl⟩⟩
    refine ⟨⟨IsLocalization.mk' (Localization.Away s) a sk,
      ⟨algebraMap A (Localization.Away s) t, ⟨t, ht, rfl⟩⟩⟩, ?_⟩
    change z * f (algebraMap A (Localization.Away s) t) =
      f (IsLocalization.mk' (Localization.Away s) a sk)
    apply ((IsLocalization.Away.algebraMap_isUnit s').pow k).mul_left_cancel
    have hsk : algebraMap B (Localization.Away s') s' ^ k =
        f (algebraMap A (Localization.Away s) (s ^ k)) := by
      rw [hf_map, map_pow, map_pow]
    calc algebraMap B (Localization.Away s') s' ^ k * (z * f (algebraMap A (Localization.Away s) t))
        = algebraMap B (Localization.Away s') (algebraMap A B t) *
            (z * algebraMap B (Localization.Away s') s' ^ k) := by
            rw [hf_map]; ring
      _ = algebraMap B (Localization.Away s') (algebraMap A B a) := by
            rw [hx', ← map_mul, mul_comm, hta]
      _ = algebraMap B (Localization.Away s') s' ^ k *
            f (IsLocalization.mk' (Localization.Away s) a sk) := by
            rw [hsk, ← map_mul, IsLocalization.mk'_spec' (Localization.Away s) a sk, hf_map]
  · obtain ⟨k₁, a₁, ha₁⟩ := IsLocalization.Away.surj s x
    obtain ⟨k₂, a₂, ha₂⟩ := IsLocalization.Away.surj s y
    have ha₁' : x * algebraMap A (Localization.Away s) (s ^ k₁) =
        algebraMap A (Localization.Away s) a₁ := by simpa [map_pow] using ha₁
    have ha₂' : y * algebraMap A (Localization.Away s) (s ^ k₂) =
        algebraMap A (Localization.Away s) a₂ := by simpa [map_pow] using ha₂
    have heq1 : algebraMap B (Localization.Away s') (algebraMap A B (a₁ * s ^ k₂)) =
        algebraMap B (Localization.Away s') (algebraMap A B (a₂ * s ^ k₁)) := by
      have hfx : f x * f (algebraMap A (Localization.Away s) (s ^ k₁)) =
          f (algebraMap A (Localization.Away s) a₁) := by rw [← map_mul, ha₁']
      have hfy : f y * f (algebraMap A (Localization.Away s) (s ^ k₂)) =
          f (algebraMap A (Localization.Away s) a₂) := by rw [← map_mul, ha₂']
      have h1 : f (algebraMap A (Localization.Away s) (a₁ * s ^ k₂)) =
          f (algebraMap A (Localization.Away s) (a₂ * s ^ k₁)) := by
        rw [map_mul, map_mul, map_mul, map_mul, ← hfx, ← hfy,
          show f x = f y from hxy]; ring
      rwa [hf_map, hf_map] at h1
    obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq s' heq1
    have heq2 : algebraMap A B (s ^ l * (a₁ * s ^ k₂)) =
        algebraMap A B (s ^ l * (a₂ * s ^ k₁)) := by
      simpa [s', map_pow, map_mul] using hl
    obtain ⟨t_sub, hteq⟩ := (IsLocalization.eq_iff_exists S B).mp heq2
    refine ⟨⟨algebraMap A (Localization.Away s) (t_sub : A), ⟨(t_sub : A), t_sub.2, rfl⟩⟩, ?_⟩
    apply ((IsLocalization.Away.algebraMap_isUnit s).pow (l + k₁ + k₂)).mul_left_cancel
    have hpow_l : algebraMap A (Localization.Away s) (s ^ (l + k₁ + k₂)) =
        algebraMap A (Localization.Away s) (s ^ l) * algebraMap A (Localization.Away s) (s ^ k₁) *
          algebraMap A (Localization.Away s) (s ^ k₂) := by
      simp [pow_add, map_mul]
    calc algebraMap A (Localization.Away s) s ^ (l + k₁ + k₂) *
            (algebraMap A (Localization.Away s) (t_sub : A) * x)
        = algebraMap A (Localization.Away s) (t_sub : A) *
            algebraMap A (Localization.Away s) (s ^ l) *
            algebraMap A (Localization.Away s) (s ^ k₂) *
            (x * algebraMap A (Localization.Away s) (s ^ k₁)) := by
              rw [← map_pow, hpow_l]; ring
      _ = algebraMap A (Localization.Away s) ((t_sub : A) * (s ^ l * (a₁ * s ^ k₂))) := by
            rw [ha₁']; simp [map_mul]; ring
      _ = algebraMap A (Localization.Away s) ((t_sub : A) * (s ^ l * (a₂ * s ^ k₁))) := by
            rw [hteq]
      _ = algebraMap A (Localization.Away s) (t_sub : A) *
            algebraMap A (Localization.Away s) (s ^ l) *
            algebraMap A (Localization.Away s) (s ^ k₁) *
            (y * algebraMap A (Localization.Away s) (s ^ k₂)) := by
              rw [ha₂']; simp [map_mul]; ring
      _ = algebraMap A (Localization.Away s) s ^ (l + k₁ + k₂) *
            (algebraMap A (Localization.Away s) (t_sub : A) * y) := by
              rw [← map_pow, hpow_l]; ring

/-- Over a local ring `R'`, if `s' ∈ maximalIdeal R'` has no power in `Ideal.ofList rs'` and
`rs'` is weakly regular on `Localization.Away s'`, then
`Localization.Away s' ⧸ Ideal.ofList rs' • ⊤` has projective dimension at least `rs'.length + 1`. -/
private lemma le_projectiveDimension_localizationAway_quotient_local {R' : Type v} [CommRing R']
    [IsLocalRing R'] {s' : R'} (hs' : s' ∈ maximalIdeal R') {rs' : List R'}
    (hpow : ∀ k : ℕ, s' ^ k ∉ Ideal.ofList rs')
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Localization.Away s') rs') :
    ((rs'.length + 1 : ℕ) : WithBot ℕ∞) ≤
      projectiveDimension (ModuleCat.of R'
        (Localization.Away s' ⧸
          Ideal.ofList rs' • (⊤ : Submodule R' (Localization.Away s')))) := by
  let I' : Ideal R' := Ideal.ofList rs'
  let U' : ModuleCat.{v} R' := ModuleCat.of R' (Localization.Away s')
  let W' : ModuleCat.{v} R' := ModuleCat.of R' (ℕ →₀ (R' ⧸ I'))
  have hExt1 : Nontrivial (Ext U' W' 1) :=
    nontrivial_ext_one_localizationAway_finsupp hs' hpow
  have hann_W' : ∀ r ∈ rs', r ∈ Module.annihilator R' W' := fun r hr ↦
    Module.mem_annihilator.mpr fun w ↦ by
      ext k
      change Ideal.Quotient.mk I' r * w k = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span hr), zero_mul]
  have hExt_full := nontrivial_ext_quotient_ofList_of_isWeaklyRegular rfl U' W' 1 hreg hann_W' hExt1
  let Q' : ModuleCat.{v} R' :=
    ModuleCat.of R' (U' ⧸ Ideal.ofList rs' • (⊤ : Submodule R' U'))
  by_contra hlt; push Not at hlt
  have hle_d : projectiveDimension Q' ≤ (rs'.length : WithBot ℕ∞) := by
    cases hpdQ : projectiveDimension Q' with
    | bot => exact bot_le
    | coe x =>
      cases x with
      | top => rw [hpdQ] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe m =>
        rw [hpdQ] at hlt
        have hm : m < rs'.length + 1 := by exact_mod_cast hlt
        exact_mod_cast (by omega : m ≤ rs'.length)
  have : HasProjectiveDimensionLT Q' (rs'.length + 1) := (projectiveDimension_le_iff Q' _).mp hle_d
  have hsub : Subsingleton (Ext Q' W' (1 + rs'.length)) := by
    rw [add_comm 1 rs'.length]
    exact HasProjectiveDimensionLT.subsingleton Q' (rs'.length + 1) (rs'.length + 1) le_rfl W'
  exact not_nontrivial_iff_subsingleton.mpr hsub hExt_full

/-- Any `T`-linear equivalence from a `Localization S`-module to an `R'`-module (with
`IsLocalization S R'`) upgrades automatically to a semilinear equivalence along
`IsLocalization.algEquiv S (Localization S) R'`. -/
private noncomputable def semiLinearEquivOfLocalization {T : Type u} [CommRing T]
    (S : Submonoid T) (R' : Type v) [CommRing R'] [Algebra T R'] [IsLocalization S R']
    [RingHomInvPair
      (RingHomClass.toRingHom (IsLocalization.algEquiv S (Localization S) R').toRingEquiv)
      (RingHomClass.toRingHom (IsLocalization.algEquiv S (Localization S) R').toRingEquiv.symm)]
    [RingHomInvPair
      (RingHomClass.toRingHom (IsLocalization.algEquiv S (Localization S) R').toRingEquiv.symm)
      (RingHomClass.toRingHom (IsLocalization.algEquiv S (Localization S) R').toRingEquiv)]
    {N₁ : Type*} [AddCommGroup N₁] [Module T N₁] [Module (Localization S) N₁]
    [IsScalarTower T (Localization S) N₁]
    {N₂ : Type*} [AddCommGroup N₂] [Module T N₂] [Module R' N₂] [IsScalarTower T R' N₂]
    (e : N₁ ≃ₗ[T] N₂) :
    N₁ ≃ₛₗ[RingHomClass.toRingHom (IsLocalization.algEquiv S (Localization S) R').toRingEquiv]
      N₂ :=
  let eTp := IsLocalization.algEquiv S (Localization S) R'
  { e with
    map_smul' := fun r x ↦ by
      obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj S r
      have hu : IsUnit (algebraMap T R' (t : T)) := IsLocalization.map_units R' t
      have h1 : algebraMap T R' (t : T) • e (r • x) =
          algebraMap T R' (t : T) • (eTp r • e x) := by
        have hLHS : algebraMap T R' (t : T) • e (r • x) = a • e x := by
          rw [algebraMap_smul, ← e.map_smul, ← algebraMap_smul (Localization S), ← mul_smul,
            mul_comm, hat, algebraMap_smul, e.map_smul]
        have hRHS : algebraMap T R' (t : T) • (eTp r • e x) = a • e x := by
          rw [← mul_smul, ← eTp.commutes (t : T), ← map_mul, mul_comm, hat, eTp.commutes a,
            algebraMap_smul]
        exact hLHS.trans hRHS.symm
      have h2 := congrArg ((↑hu.unit⁻¹ : R') • ·) h1
      rw [← mul_smul, ← mul_smul, hu.val_inv_mul, one_smul, one_smul] at h2
      exact h2 }

/-- Projective dimension comparison along localization: if `R'` is a `v`-small localization of `T`
at `S` and `φ : M →ₗ[T] N` exhibits an `R'`-module `N` as the localization of `M` at `S`, then
`projectiveDimension (M.localizedModule S) = projectiveDimension (ModuleCat.of R' N)`. -/
private lemma projectiveDimension_localizedModule_eq_of_isLocalizedModule {T : Type u}
    [CommRing T] [Small.{v} T] (S : Submonoid T) (R' : Type v) [CommRing R'] [Algebra T R']
    [IsLocalization S R'] (M : ModuleCat.{v} T) {N : Type v} [AddCommGroup N] [Module T N]
    [Module R' N] [IsScalarTower T R' N] (φ : M →ₗ[T] N) (hφ : IsLocalizedModule S φ) :
    projectiveDimension (M.localizedModule S) = projectiveDimension (ModuleCat.of R' N) := by
  let Tp := Localization S
  have : Small.{v} Tp := small_of_surjective Localization.mkHom_surjective
  have : Small.{v} (LocalizedModule S M) :=
    small_of_surjective (IsLocalizedModule.mk'_surjective S (LocalizedModule.mkLinearMap S M))
  have : IsScalarTower T Tp (M.localizedModule S) :=
    (equivShrink.{v} (LocalizedModule S M)).symm.isScalarTower T Tp
  let eShrinkT : (M.localizedModule S : Type v) ≃ₗ[T] LocalizedModule S M :=
    Shrink.linearEquiv.{v} T (LocalizedModule S M)
  let eLocT : LocalizedModule S M ≃ₗ[T] N :=
    IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S M) φ
  let eTp : Tp ≃+* R' := (IsLocalization.algEquiv S Tp R').toRingEquiv
  have _ := RingHomInvPair.of_ringEquiv eTp
  have _ := RingHomInvPair.symm (eTp : Tp →+* R') (eTp.symm : R' →+* Tp)
  exact ModuleCat.projectiveDimension_eq_of_semiLinearEquiv.{v, v} eTp
    (semiLinearEquivOfLocalization S R' (eShrinkT.trans eLocT))

/-- Precomposing an `IsLocalizedModule` linear map with a linear equivalence preserves
`IsLocalizedModule`. -/
private lemma isLocalizedModule_comp_linearEquiv {T : Type u} [CommRing T] (S : Submonoid T)
    {M₀ : Type*} [AddCommGroup M₀] [Module T M₀] {M₁ : Type*} [AddCommGroup M₁] [Module T M₁]
    {N : Type*} [AddCommGroup N] [Module T N] (e : M₀ ≃ₗ[T] M₁) (φ : M₁ →ₗ[T] N)
    (hφ : IsLocalizedModule S φ) :
    IsLocalizedModule S (φ.comp e.toLinearMap) :=
  ⟨fun s ↦ hφ.map_units s,
    fun z ↦ by
      obtain ⟨⟨m₁, t⟩, hm₁⟩ := hφ.surj z
      exact ⟨⟨e.symm m₁, t⟩, by
        change (t : T) • z = φ (e (e.symm m₁))
        rw [e.apply_symm_apply]; exact hm₁⟩,
    fun {_ _} hxy ↦ by
      obtain ⟨t, ht⟩ := hφ.eq_iff_exists.mp hxy
      refine ⟨t, e.injective ?_⟩
      rw [Submonoid.smul_def, Submonoid.smul_def] at ht ⊢
      rw [map_smul, map_smul]; exact ht⟩

/-- If `as` is weakly regular on `Localization.Away s` and `IsLocalization S R'`, then
`as.map (algebraMap T R')` is weakly regular on `Localization.Away (algebraMap T R' s)`. -/
private lemma isWeaklyRegular_awayToAway {T : Type u} [CommRing T] (S : Submonoid T)
    {R' : Type v} [CommRing R'] [Algebra T R'] [IsLocalization S R'] {s : T} {as : List T}
    (hreg_s : RingTheory.Sequence.IsWeaklyRegular (Localization.Away s)
      (as.map (algebraMap T (Localization.Away s)))) :
    RingTheory.Sequence.IsWeaklyRegular (Localization.Away (algebraMap T R' s))
      (as.map (algebraMap T R')) := by
  let Ts := Localization.Away s
  let s' : R' := algebraMap T R' s
  let _ : Algebra Ts (Localization.Away s') := (localizationAwayToAway (B := R') s).toAlgebra
  have _ : IsLocalization (Submonoid.map (algebraMap T Ts) S) (Localization.Away s') :=
    isLocalization_awayToAway (B := R') S s
  have : Module.Flat Ts (Localization.Away s') :=
    IsLocalization.flat _ (Submonoid.map (algebraMap T Ts) S)
  have hreg_ps := RingTheory.Sequence.IsWeaklyRegular.of_flat
    (R := Ts) (S := Localization.Away s') hreg_s
  have hlist_eq : (as.map (algebraMap T Ts)).map (algebraMap Ts (Localization.Away s')) =
      (as.map (algebraMap T R')).map (algebraMap R' (Localization.Away s')) := by
    simp only [List.map_map]
    exact List.map_congr_left fun a _ ↦ localizationAwayToAway_algebraMap (B := R') s a
  rw [hlist_eq] at hreg_ps
  exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
    (Localization.Away s') (Localization.Away s') (as.map (algebraMap T R'))).mp hreg_ps

/-- If `q < p` are primes, `s ∉ q`, and `as ⊆ q`, then no power of `algebraMap T R' s` lies in
`Ideal.ofList (as.map (algebraMap T R'))` in any localization `R'` of `T` at `p`. -/
private lemma notMem_ofList_pow_atPrime {T : Type u} [CommRing T] {p q : Ideal T} [p.IsPrime]
    [q.IsPrime] (hqlt : q < p) {s : T} (hsq : s ∉ q) {as : List T} (has_mem : ∀ a ∈ as, a ∈ q)
    {R' : Type v} [CommRing R'] [Algebra T R'] [IsLocalization.AtPrime R' p] :
    ∀ k : ℕ, (algebraMap T R' s) ^ k ∉ Ideal.ofList (as.map (algebraMap T R')) := by
  intro k hk
  have hmem_R' : algebraMap T R' (s ^ k) ∈ (Ideal.ofList as).map (algebraMap T R') := by
    rwa [Ideal.map_ofList, map_pow]
  obtain ⟨⟨⟨b, hb_as⟩, t_sub⟩, hteq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff p.primeCompl R').mp hmem_R'
  have hteq' : algebraMap T R' (s ^ k * (t_sub : T)) = algebraMap T R' b := by
    rw [map_mul]; exact hteq
  obtain ⟨u_sub, hueq⟩ := (IsLocalization.eq_iff_exists p.primeCompl R').mp hteq'
  have hmem_q : (u_sub : T) * ((t_sub : T) * s ^ k) ∈ q := by
    have heq : (u_sub : T) * ((t_sub : T) * s ^ k) = (u_sub : T) * b := by
      linear_combination hueq
    have hofList_le : Ideal.ofList as ≤ q := by
      rw [Ideal.ofList, Ideal.span_le]; exact fun a ha ↦ has_mem a ha
    exact heq ▸ Ideal.mul_mem_left q (u_sub : T) (hofList_le hb_as)
  exact ‹q.IsPrime›.mul_notMem (fun huq ↦ u_sub.2 (hqlt.le huq))
    (‹q.IsPrime›.mul_notMem (fun htq ↦ t_sub.2 (hqlt.le htq))
      (fun hsk ↦ hsq (‹q.IsPrime›.mem_of_pow_mem k hsk))) hmem_q

/-- Canonical `T`-linear map from `Localization.Away s ⧸ Ideal.ofList (as.map (algebraMap T _))`
to `Localization.Away (algebraMap T R' s) ⧸ (Ideal.ofList (as.map (algebraMap T R'))).map _`. -/
private noncomputable def quotientAwayToAwayLinearMap {T : Type u} [CommRing T]
    {R' : Type v} [CommRing R'] [Algebra T R'] (s : T) (as : List T) :
    (Localization.Away s ⧸ Ideal.ofList (as.map (algebraMap T (Localization.Away s)))) →ₗ[T]
      (Localization.Away (algebraMap T R' s) ⧸
        (Ideal.ofList (as.map (algebraMap T R'))).map
          (algebraMap R' (Localization.Away (algebraMap T R' s)))) :=
  let Ts := Localization.Away s
  let s' : R' := algebraMap T R' s
  let I_s' : Ideal (Localization.Away s') :=
    (Ideal.ofList (as.map (algebraMap T R'))).map (algebraMap R' (Localization.Away s'))
  let φRing : (Ts ⧸ Ideal.ofList (as.map (algebraMap T Ts))) →+* (Localization.Away s' ⧸ I_s') :=
    Ideal.Quotient.lift (Ideal.ofList (as.map (algebraMap T Ts)))
      ((Ideal.Quotient.mk I_s').comp (localizationAwayToAway (B := R') s)) fun _ hx ↦ by
        refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
        have hlist : (as.map (algebraMap T Ts)).map (localizationAwayToAway (B := R') s) =
            (as.map (algebraMap T R')).map (algebraMap R' (Localization.Away s')) := by
          simp only [List.map_map]
          exact List.map_congr_left fun a _ ↦ localizationAwayToAway_algebraMap (B := R') s a
        have hI : (Ideal.ofList (as.map (algebraMap T Ts))).map
            (localizationAwayToAway (B := R') s) = I_s' := by
          rw [Ideal.map_ofList, hlist, ← Ideal.map_ofList]
        exact hI ▸ Ideal.mem_map_of_mem _ hx
  { toFun := φRing
    map_add' := φRing.map_add
    map_smul' := fun r m ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
      change φRing (Ideal.Quotient.mk _ (algebraMap T Ts r) * Ideal.Quotient.mk _ x) =
        Ideal.Quotient.mk I_s' (algebraMap T (Localization.Away s') r) * φRing _
      rw [map_mul]
      congr 1
      change Ideal.Quotient.mk I_s' (localizationAwayToAway (B := R') s (algebraMap T Ts r)) =
        Ideal.Quotient.mk I_s' (algebraMap T (Localization.Away s') r)
      rw [localizationAwayToAway_algebraMap,
        IsScalarTower.algebraMap_apply T R' (Localization.Away s')] }

/-- `quotientAwayToAwayLinearMap s as` exhibits its codomain as the localization of its domain at
`S : Submonoid T` whenever `IsLocalization S R'`. -/
private lemma isLocalizedModule_quotientAwayToAwayLinearMap {T : Type u} [CommRing T]
    (S : Submonoid T) {R' : Type v} [CommRing R'] [Algebra T R'] [IsLocalization S R']
    (s : T) (as : List T) :
    IsLocalizedModule S (quotientAwayToAwayLinearMap (R' := R') s as) := by
  let Ts := Localization.Away s
  let s' : R' := algebraMap T R' s
  let I_s' : Ideal (Localization.Away s') :=
    (Ideal.ofList (as.map (algebraMap T R'))).map (algebraMap R' (Localization.Away s'))
  let f_s_to_ps : Ts →+* Localization.Away s' := localizationAwayToAway (B := R') s
  let _ : Algebra Ts (Localization.Away s') := f_s_to_ps.toAlgebra
  have _ : IsLocalization (Submonoid.map (algebraMap T Ts) S) (Localization.Away s') :=
    isLocalization_awayToAway (B := R') S s
  have hI : (Ideal.ofList (as.map (algebraMap T Ts))).map f_s_to_ps = I_s' := by
    have hlist : (as.map (algebraMap T Ts)).map f_s_to_ps =
        (as.map (algebraMap T R')).map (algebraMap R' (Localization.Away s')) := by
      simp only [List.map_map]
      exact List.map_congr_left fun a _ ↦ localizationAwayToAway_algebraMap (B := R') s a
    rw [Ideal.map_ofList, hlist, ← Ideal.map_ofList]
  let g_loc : (Ts ⧸ Ideal.ofList (as.map (algebraMap T Ts))) →ₗ[Ts]
      (Localization.Away s' ⧸ (Ideal.ofList (as.map (algebraMap T Ts))).map f_s_to_ps) :=
    Submodule.liftQ (Ideal.ofList (as.map (algebraMap T Ts)))
      ((((Ideal.ofList (as.map (algebraMap T Ts))).map f_s_to_ps).mkQ.restrictScalars Ts).comp
        (Algebra.linearMap Ts (Localization.Away s')))
      fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_map_of_mem _ hx)
  have hTs_loc : IsLocalizedModule (Submonoid.map (algebraMap T Ts) S) g_loc :=
    isLocalizedModule_quotient_liftQ (B := Localization.Away s')
      (Submonoid.map (algebraMap T Ts) S) (Ideal.ofList (as.map (algebraMap T Ts)))
  let eQ : (Localization.Away s' ⧸ (Ideal.ofList (as.map (algebraMap T Ts))).map f_s_to_ps) ≃+*
      (Localization.Away s' ⧸ I_s') := Ideal.quotEquivOfEq hI
  have hφ_eq (m : Ts ⧸ Ideal.ofList (as.map (algebraMap T Ts))) :
      quotientAwayToAwayLinearMap (R' := R') s as m = eQ (g_loc m) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m; rfl
  have hsmul_eq (t : T) (q : Localization.Away s' ⧸ I_s') :
      t • q = eQ (algebraMap T Ts t • eQ.symm q) := by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Algebra.smul_def, Algebra.smul_def]
    change Ideal.Quotient.mk I_s' (algebraMap T (Localization.Away s') t) *
        Ideal.Quotient.mk I_s' u =
      eQ (Ideal.Quotient.mk _ (f_s_to_ps (algebraMap T Ts t)) * Ideal.Quotient.mk _ u)
    rw [map_mul]
    congr 1
    change Ideal.Quotient.mk I_s' (algebraMap T (Localization.Away s') t) =
      Ideal.Quotient.mk I_s' (f_s_to_ps (algebraMap T Ts t))
    rw [localizationAwayToAway_algebraMap, IsScalarTower.algebraMap_apply T R']
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have hu := hTs_loc.map_units ⟨algebraMap T Ts t, ⟨t, ht, rfl⟩⟩
    rw [Module.End.isUnit_iff] at hu ⊢
    refine ⟨fun a b hab ↦ eQ.symm.injective (hu.1 (eQ.injective ?_)), fun b ↦ ?_⟩
    · change eQ (algebraMap T Ts t • eQ.symm a) = eQ (algebraMap T Ts t • eQ.symm b)
      rw [← hsmul_eq, ← hsmul_eq]; exact hab
    · obtain ⟨c, hc⟩ := hu.2 (eQ.symm b)
      refine ⟨eQ c, ?_⟩
      change t • eQ c = b
      rw [hsmul_eq, eQ.symm_apply_apply]
      have hc' : algebraMap T Ts t • c = eQ.symm b := hc
      rw [hc', eQ.apply_symm_apply]
  · obtain ⟨⟨m0, ⟨_, ⟨t, ht, rfl⟩⟩⟩, hm0⟩ := hTs_loc.surj (eQ.symm z)
    refine ⟨⟨m0, ⟨t, ht⟩⟩, ?_⟩
    change t • z = quotientAwayToAwayLinearMap (R' := R') s as m0
    rw [hsmul_eq, hφ_eq]
    exact congrArg eQ hm0
  · have hxy' : g_loc x = g_loc y := eQ.injective ((hφ_eq x).symm.trans (hxy.trans (hφ_eq y)))
    obtain ⟨⟨_, ⟨t, ht, rfl⟩⟩, hteq⟩ := (hTs_loc.eq_iff_exists).mp hxy'
    refine ⟨⟨t, ht⟩, ?_⟩
    change t • x = t • y
    rw [← algebraMap_smul Ts t, ← algebraMap_smul Ts t]
    exact hteq

/-- Projective dimension lower bound obtained by localizing the `v`-shrunk quotient
`Localization.Away s ⧸ Ideal.ofList (as.map (algebraMap T _))` at a prime `p` and transferring
along a `v`-small copy `R'` of `Localization.AtPrime p`. -/
private lemma le_projectiveDimension_shrink_quotient_away {T : Type u} [CommRing T] [Small.{v} T]
    {p q : Ideal T} [p.IsPrime] [q.IsPrime] (hqlt : q < p)
    {s : T} (hsp : s ∈ p) (hsq : s ∉ q) {as : List T} (has_mem : ∀ a ∈ as, a ∈ q)
    (hreg_s : RingTheory.Sequence.IsWeaklyRegular (Localization.Away s)
      (as.map (algebraMap T (Localization.Away s))))
    {R' : Type v} [CommRing R'] [Algebra T R'] [IsLocalization.AtPrime R' p]
    [Small.{v}
      (Localization.Away s ⧸ Ideal.ofList (as.map (algebraMap T (Localization.Away s))))] :
    ((as.length + 1 : ℕ) : WithBot ℕ∞) ≤
      projectiveDimension (ModuleCat.of T
        (Shrink.{v}
          (Localization.Away s ⧸ Ideal.ofList (as.map (algebraMap T (Localization.Away s)))))) := by
  have : IsLocalRing R' := IsLocalization.AtPrime.isLocalRing R' p
  refine le_trans ?_
    (ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule p.primeCompl _)
  rw [projectiveDimension_localizedModule_eq_of_isLocalizedModule p.primeCompl R'
    (ModuleCat.of T
      (Shrink.{v}
        (Localization.Away s ⧸ Ideal.ofList (as.map (algebraMap T (Localization.Away s))))))
    ((quotientAwayToAwayLinearMap (R' := R') s as).comp
      (Shrink.linearEquiv.{v} T
        (Localization.Away s ⧸
          Ideal.ofList (as.map (algebraMap T (Localization.Away s))))).toLinearMap)
    (isLocalizedModule_comp_linearEquiv p.primeCompl
      (Shrink.linearEquiv.{v} T
        (Localization.Away s ⧸ Ideal.ofList (as.map (algebraMap T (Localization.Away s)))))
      (quotientAwayToAwayLinearMap (R' := R') s as)
      (isLocalizedModule_quotientAwayToAwayLinearMap (R' := R') p.primeCompl s as))]
  let eQuot : (Localization.Away (algebraMap T R' s) ⧸
        (Ideal.ofList (as.map (algebraMap T R'))).map
          (algebraMap R' (Localization.Away (algebraMap T R' s)))) ≃ₗ[R']
      (Localization.Away (algebraMap T R' s) ⧸
        Ideal.ofList (as.map (algebraMap T R')) •
          (⊤ : Submodule R' (Localization.Away (algebraMap T R' s)))) :=
    (Submodule.Quotient.restrictScalarsEquiv R' _).symm.trans
      (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map _).symm)
  rw [projectiveDimension_eq_of_iso eQuot.toModuleIso]
  simpa [List.length_map] using le_projectiveDimension_localizationAway_quotient_local
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff R' p s).mpr hsp)
    (notMem_ofList_pow_atPrime hqlt hsq has_mem)
    (isWeaklyRegular_awayToAway (R' := R') p.primeCompl hreg_s)

/-- **Bass's module construction**: over a `v`-small commutative Noetherian ring `T`, for every
prime ideal `p` of finite height `e : ℕ`, there exists a `T`-module `M : ModuleCat.{v} T` whose
projective dimension equals `e`. -/
theorem ModuleCat.exists_projectiveDimension_eq_height {T : Type u} [CommRing T]
    [IsNoetherianRing T] [Small.{v} T] (p : Ideal T) [p.IsPrime] {e : ℕ}
    (he : p.height = e) :
    ∃ M : ModuleCat.{v} T, projectiveDimension M = (e : WithBot ℕ∞) := by
  cases e with
  | zero =>
    have : Nontrivial T := ⟨⟨0, 1, fun h01 ↦ ‹p.IsPrime›.ne_top
      (Ideal.eq_top_of_isUnit_mem p (h01 ▸ p.zero_mem) isUnit_one)⟩⟩
    let M : ModuleCat.{v} T := ModuleCat.of T (Shrink.{v} T)
    have : Nontrivial M := (equivShrink.{v} T).symm.nontrivial
    have : Module.Projective T M := Module.Projective.of_equiv (Shrink.linearEquiv.{v} T T).symm
    have : Projective M := (IsProjective.iff_projective M).mp inferInstance
    exact ⟨M, by simpa using ModuleCat.projectiveDimension_eq_zero_of_projective M⟩
  | succ d =>
    let Tp := Localization.AtPrime p
    obtain ⟨Q, hQp, hQlt, hQdepth⟩ := IsLocalRing.exists_prime_lt_maximalIdeal_depth_ge Tp
      (e := d + 1) (Nat.le_add_left 1 d)
      (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p Tp, he]; rfl)
    let q : Ideal T := Q.under T
    have hqp : q.IsPrime := Ideal.IsPrime.under T Q
    have hqlt : q < p := lt_of_le_of_ne
      (Localization.AtPrime.under_maximalIdeal (R := T) (I := p) ▸ Ideal.comap_mono hQlt.le)
      fun heq ↦ hQlt.ne <| by
        have h1 : (IsLocalization.AtPrime.orderIsoOfPrime Tp p) ⟨Q, hQp⟩ =
            (IsLocalization.AtPrime.orderIsoOfPrime Tp p)
              ⟨maximalIdeal Tp, (maximalIdeal.isMaximal Tp).isPrime⟩ :=
          Subtype.ext (heq.trans (Localization.AtPrime.under_maximalIdeal (R := T) (I := p)).symm)
        exact congrArg Subtype.val ((IsLocalization.AtPrime.orderIsoOfPrime Tp p).injective h1)
    let Tq := Localization.AtPrime q
    have : IsLocalization.AtPrime (Localization.AtPrime Q) q :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization p.primeCompl _ Q
    let eQ : Localization.AtPrime Q ≃+* Tq :=
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime Q) Tq).toRingEquiv
    obtain ⟨rsq, hlen_rsq, hmem_rsq, hreg_rsq⟩ :=
      IsLocalRing.exists_isWeaklyRegular_of_le_depth (ModuleCat.of Tq Tq)
        (by rw [← eQ.depth_self_eq]; simpa using hQdepth : (d : ℕ∞) ≤ _)
    have hclear : ∀ x : Tq, x ∈ maximalIdeal Tq →
        ∃ (a : T) (u : Tqˣ), a ∈ q ∧ algebraMap T Tq a = (u : Tq) * x := fun x hx ↦ by
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj q.primeCompl x
      exact ⟨a, (IsLocalization.map_units Tq b).unit,
        (IsLocalization.AtPrime.to_map_mem_maximal_iff Tq q a).mp
          (hab ▸ Ideal.mul_mem_right _ _ hx), by rw [← hab, mul_comm]; rfl⟩
    choose f_a f_u hfa_mem hfa_eq using fun i : Fin rsq.length ↦
      hclear (rsq[i.1]) (hmem_rsq _ (List.getElem_mem i.2))
    let as : List T := List.ofFn f_a
    have has_len : as.length = d := by simp [as, hlen_rsq]
    have has_mem : ∀ a ∈ as, a ∈ q := fun a ha ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hfa_mem i
    have has_reg_q : RingTheory.Sequence.IsWeaklyRegular Tq (as.map (algebraMap T Tq)) :=
      isWeaklyRegular_of_unit_mul (by simp [as])
        (fun i ↦ ⟨f_u i, by simp [as, hfa_eq i]⟩) hreg_rsq
    let Bad : Set (Ideal T) :=
      ⋃ i ∈ Finset.range d, {P ∈ associatedPrimes T (T ⧸ Ideal.ofList (as.take i)) | ¬ P ≤ q}
    have hBad_fin : Bad.Finite :=
      (Finset.finite_toSet _).biUnion fun i _ ↦
        (associatedPrimes.finite T (T ⧸ Ideal.ofList (as.take i))).subset fun _ h ↦ h.1
    let B : Finset (Ideal T) := hBad_fin.toFinset
    choose bElem hb_mem hb_notq using fun P : {P : Ideal T // P ∈ B} ↦
      Set.not_subset.mp ((Set.mem_iUnion₂.mp (hBad_fin.mem_toFinset.mp P.2)).choose_spec.2.2)
    obtain ⟨y, hyp, hyq⟩ := Set.not_subset.mp (not_le_of_gt hqlt)
    let s : T := y * ∏ P : {P : Ideal T // P ∈ B}, bElem P
    have hsp : s ∈ p := Ideal.mul_mem_right _ p hyp
    have hsq : s ∉ q :=
      hqp.mul_notMem hyq (q.primeCompl.prod_mem fun P _ ↦ hb_notq P)
    have hreg_s : RingTheory.Sequence.IsWeaklyRegular (Localization.Away s)
        (as.map (algebraMap T (Localization.Away s))) :=
      isWeaklyRegular_localizationAway_of_atPrime has_reg_q fun i hi P hP_ass hs_notP ↦ by
        by_contra hnotle
        have hPB : P ∈ B := hBad_fin.mem_toFinset.mpr
          (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (has_len ▸ hi), hP_ass, hnotle⟩)
        obtain ⟨c, hc⟩ :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem bElem (Finset.mem_univ ⟨P, hPB⟩)) y
        have hs_eq : s = bElem ⟨P, hPB⟩ * c := hc
        exact hs_notP (hs_eq ▸ Ideal.mul_mem_right c P (hb_mem ⟨P, hPB⟩))
    let Ts := Localization.Away s
    have : Small.{v} Ts := small_of_surjective Localization.mkHom_surjective
    have : Small.{v} (Ts ⧸ Ideal.ofList (as.map (algebraMap T Ts))) :=
      small_of_surjective Ideal.Quotient.mk_surjective
    let M0 := Ts ⧸ Ideal.ofList (as.map (algebraMap T Ts))
    let M : ModuleCat.{v} T := ModuleCat.of T (Shrink.{v} M0)
    have : IsScalarTower T Ts (Shrink.{v} M0) := (equivShrink.{v} M0).symm.isScalarTower T Ts
    have hpd_Ts : HasProjectiveDimensionLE (ModuleCat.of Ts (Shrink.{v} M0)) d := by
      simpa [has_len] using Ideal.hasProjectiveDimensionLE_quotient_ofList_of_isWeaklyRegular.{u, v}
        hreg_s
    have hpd_le : projectiveDimension M ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      have h1 := ModuleCat.projectiveDimension_restrictScalars_localizationAway_le s (Shrink.{v} M0)
      have h2 := add_le_add_left
        ((projectiveDimension_le_iff (ModuleCat.of Ts (Shrink.{v} M0)) d).mpr hpd_Ts) 1
      exact h1.trans (by simpa [Nat.cast_succ] using h2)
    have hpd_ge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ projectiveDimension M := by
      have : Small.{v} Tp := small_of_surjective Localization.mkHom_surjective
      let R' : Type v := Shrink.{v} Tp
      let eTp : R' ≃+* Tp := Shrink.ringEquiv Tp
      have : IsLocalRing R' := eTp.symm.isLocalRing
      let _ : Algebra T R' := (eTp.symm.toRingHom.comp (algebraMap T Tp)).toAlgebra
      let eTpAlg : Tp ≃ₐ[T] R' := { eTp.symm with commutes' := fun _ ↦ rfl }
      have : IsLocalization.AtPrime R' p :=
        IsLocalization.isLocalization_of_algEquiv p.primeCompl eTpAlg
      simpa [has_len] using
        le_projectiveDimension_shrink_quotient_away (R' := R') hqlt hsp hsq has_mem hreg_s
    exact ⟨M, le_antisymm hpd_le hpd_ge⟩

/-- **Bass's lower bound (`\eqref{classical}`, projective lower bound)**: for every `v`-small
commutative Noetherian ring `T`, `ringKrullDim T ≤ Ring.finitisticProjectiveDimension.{v} T`. -/
theorem Ring.ringKrullDim_le_finitisticProjectiveDimension (T : Type u) [CommRing T]
    [IsNoetherianRing T] [Small.{v} T] :
    ringKrullDim T ≤ Ring.finitisticProjectiveDimension.{v} T := by
  by_cases hsub : Subsingleton T
  · rw [ringKrullDim_eq_bot_iff_subsingleton.mpr hsub]; exact bot_le
  have : Nontrivial T := not_subsingleton_iff_nontrivial.mp hsub
  rw [ringKrullDim, Order.krullDim_eq_iSup_height]
  refine iSup_le fun p ↦ ?_
  have hht_eq : Order.height p = p.asIdeal.height := (PrimeSpectrum.height_eq_orderHeight p).symm
  have hht_ne_top : p.asIdeal.height ≠ ⊤ := Ideal.height_ne_top p.isPrime.ne_top
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp hht_ne_top
  obtain ⟨M, hM⟩ := ModuleCat.exists_projectiveDimension_eq_height.{u, v} p.asIdeal he.symm
  have hfin : projectiveDimension M ≠ ⊤ := by
    rw [hM]; exact fun htop ↦ ENat.natCast_ne_top e (WithBot.coe_injective htop)
  rw [hht_eq, ← he]
  change (e : WithBot ℕ∞) ≤ Ring.finitisticProjectiveDimension.{v} T
  rw [← hM]
  exact Ring.projectiveDimension_le_finitisticProjectiveDimension M hfin

end BassLowerBound

/-! ### 2. Non-vacuity witness -/

section NonVacuity

/-- Over `ℤ`, Bass's lower bound certifies `1 ≤ FPD(ℤ)`. -/
theorem Ring.one_le_finitisticProjectiveDimension_int :
    (1 : WithBot ℕ∞) ≤ Ring.finitisticProjectiveDimension.{0} ℤ := by
  have hdim : ringKrullDim ℤ = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField
  exact hdim ▸ Ring.ringKrullDim_le_finitisticProjectiveDimension.{0, 0} ℤ

end NonVacuity
