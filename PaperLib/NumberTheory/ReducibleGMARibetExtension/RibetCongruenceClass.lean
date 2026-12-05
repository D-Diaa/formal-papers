module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.DVRLatticeSaturation
public import PaperLib.NumberTheory.ReducibleGMARibetExtension.ExtensionExtRealization
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nakayama
public import TauCeti.RepresentationTheory.RestrictScalars

import Mathlib.Tactic.FinCases

/-!
# Ribet's Lemma, Congruence-Level Lattice Extensions, and `H¹`/`Ext¹` Classes

Building on `DVRLatticeSaturation` (`dvrSaturatedSubmodule`, quotient lengths, and
`latticeQuotientRep`), this module proves Ribet's lattice extension lemma at arbitrary congruence
level `𝔪^m` over a complete discrete valuation ring `R`, constructs an injective `R`-linear
homomorphism `(R ⧸ maximalIdeal R) →ₗ[R] H¹`, extracts nonzero `H¹` and `Ext¹` classes under
standard Lean axioms, and provides unconditional `3`-adic non-vacuity witnesses.

## Main declarations

* `GaloisDeformation.maximalIdeal_smul_stable`,
  `GaloisDeformation.exists_nonsplit_lattice_extension_of_isIrreducible`,
  `GaloisDeformation.exists_nonsplit_mod_maximalIdeal_extension_of_isIrreducible`,
  `GaloisDeformation.exists_nonsplit_mod_maximalIdeal_extension_of_semisimplification`,
  `GaloisDeformation.exists_nonzero_firstCohomology_of_isIrreducible_lattice`,
  `GaloisDeformation.exists_nonzero_firstCohomology_of_semisimplification`,
  `GaloisDeformation.exists_nonzero_hom_firstCohomology_of_semisimplification`,
  `GaloisDeformation.exists_nonzero_extClass_of_isIrreducible_lattice`,
  `GaloisDeformation.exists_nonzero_extClass_of_semisimplification`,
  `GaloisDeformation.ribet_padic_lattice_witness`,
  `GaloisDeformation.ribet_padic_semisimplification_witness`. -/

public section

open IsLocalRing Matrix
open scoped Pointwise

namespace GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

universe uR uK uG uV u₁ u₂ wExt

section RibetLemma

private theorem span_singleton_smul_eq_map_lsmul {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (π : R) (M : Submodule R V) :
    Ideal.span {π} • M = M.map (LinearMap.lsmul R V π) := by
  refine le_antisymm (Submodule.smul_le.mpr fun r hr x hx ↦ ?_)
    (fun _ ⟨x, hx, h⟩ ↦ h ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) hx)
  rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
  exact ⟨a • x, M.smul_mem a hx, by simp [smul_smul, mul_comm]⟩

section RibetAlgHelpers
variable {R K G V : Type*} [CommRing R] [Field K] [Algebra R K] [Group G]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

private theorem secondIso_quotient_equiv (ρ : Representation K G V) {P N M : Submodule R V}
    (hPM : P ≤ M) (hNM : N ≤ M) (hsup : P ⊔ N = M) (hP : ∀ g : G, ∀ x ∈ P, ρ g x ∈ P)
    (hN : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N) (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) :
    Nonempty ((latticeQuotientRep ρ inf_le_left hP
      (fun g x hx ↦ ⟨hP g x hx.1, hN g x hx.2⟩)).Equiv (latticeQuotientRep ρ hNM hM hN)) := by
  let φ := Submodule.mapQ ((P ⊓ N).comap P.subtype) (N.comap M.subtype) (Submodule.inclusion hPM)
    fun _ hx ↦ hx.2
  have hsurj : Function.Surjective φ := Quotient.ind fun x ↦ by
    rcases Submodule.mem_sup.mp (hsup.symm ▸ x.2 : (x : V) ∈ P ⊔ N) with ⟨p, hp, n, hn, hpn⟩
    refine ⟨Submodule.Quotient.mk ⟨p, hp⟩, (Submodule.Quotient.eq _).mpr ?_⟩
    change p - (x : V) ∈ N; rw [show (x : V) = p + n from hpn.symm]; simpa using N.neg_mem hn
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
    induction q using Submodule.Quotient.induction_on with | H x =>
      change (Submodule.Quotient.mk ⟨x.1, hPM x.2⟩ : M ⧸ N.comap M.subtype) = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq ⊢; exact ⟨x.2, hq⟩
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩) fun g ↦ by ext x; rfl⟩

private theorem quotEquiv_rep_of_eq (ρ : Representation K G V) {M N N' : Submodule R V}
    (hNM : N ≤ M) (hN'M : N' ≤ M) (heq : N = N') (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M)
    (hN : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N) (hN' : ∀ g : G, ∀ x ∈ N', ρ g x ∈ N') :
    Nonempty ((latticeQuotientRep ρ hNM hM hN).Equiv (latticeQuotientRep ρ hN'M hM hN')) := by
  subst heq; exact ⟨Representation.Equiv.refl _⟩
end RibetAlgHelpers

private theorem isFullLattice_of_pow_smul_le {R K V : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V]
    [Module R V] [Module K V] [IsScalarTower R K V] {Λ M : Submodule R V} [Λ.IsFullLattice K]
    {r : R} (hr : r ≠ 0) (hle : r • Λ ≤ M) (hup : M ≤ Λ) : M.IsFullLattice K := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite (A := K) (M := Λ)
  have hmap : (M.comap Λ.subtype).map Λ.subtype = M := by
    ext x; simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_comap]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hup hx⟩, hx, rfl⟩⟩
  refine { toIsLattice := Submodule.IsLattice.of_fg K
             (hmap ▸ (IsNoetherian.noetherian (M.comap Λ.subtype)).map _)
           span_eq_top := eq_top_iff.mpr fun v _ ↦ ?_ }
  obtain ⟨s, hs0, hsv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K Λ
    (Submodule.IsFullLattice.span_eq_top (A := K) (M := Λ)) v
  have hK0 : algebraMap R K (r * s) ≠ 0 :=
    fun h0 ↦ mul_ne_zero hr hs0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  rw [← inv_smul_smul₀ hK0 v]; refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [algebraMap_smul]; exact hle ⟨s • v, hsv, (mul_smul r s v).symm⟩

private theorem mem_ideal_smul_top_self_iff {R : Type uR} [CommRing R] (I : Ideal R) (r : R) :
    r ∈ I • (⊤ : Submodule R R) ↔ r ∈ I :=
  ⟨fun hr ↦ Submodule.smul_induction_on hr (fun _ ha b _ ↦ I.mul_mem_right b ha)
      (fun _ _ hx hy ↦ I.add_mem hx hy),
    fun hr ↦ by simpa only [smul_eq_mul, mul_one] using
      Submodule.smul_mem_smul hr (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R))⟩

private theorem precomplete_of_finite_free {R L : Type*} [CommRing R] (I : Ideal R)
    [IsPrecomplete I R] [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L]
    (f : ℕ → L) (hf : ∀ {m n : ℕ}, m ≤ n → f n - f m ∈ I ^ m • (⊤ : Submodule R L)) :
    ∃ lim : L, ∀ n : ℕ, lim - f n ∈ I ^ n • (⊤ : Submodule R L) := by
  let b := Module.Free.chooseBasis R L
  have hmem : ∀ m z, z ∈ I ^ m • (⊤ : Submodule R L) → ∀ i,
      b.repr z i ∈ I ^ m • (⊤ : Submodule R R) := fun m z hz i ↦
    Submodule.smul_induction_on hz (fun r hr _ _ ↦ by
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, mem_ideal_smul_top_self_iff]
      exact (I ^ m).mul_mem_right _ hr) (fun _ _ hx hy ↦ by
      rw [map_add, Finsupp.coe_add, Pi.add_apply]; exact Submodule.add_mem _ hx hy)
  have hcoord : ∀ i, ∃ c : R, ∀ n : ℕ,
      b.repr (f n) i ≡ c [SMOD (I ^ n • (⊤ : Submodule R R))] := fun i ↦
    IsPrecomplete.prec (I := I) (M := R) ‹_› (f := fun n ↦ b.repr (f n) i) fun {m n} hmn ↦ by
      rw [SModEq.sub_mem]; change b.repr (f m) i - b.repr (f n) i ∈ I ^ m • (⊤ : Submodule R R)
      rw [show b.repr (f m) i - b.repr (f n) i = -b.repr (f n - f m) i by
        rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, neg_sub]]
      exact Submodule.neg_mem _ (hmem _ _ (hf hmn) i)
  choose c hc using hcoord; refine ⟨∑ i, c i • b i, fun n ↦ ?_⟩
  rw [show (∑ i, c i • b i) - f n = ∑ i, (c i - b.repr (f n) i) • b i by
    conv_lhs => rw [← b.sum_repr (f n)]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul
    ((mem_ideal_smul_top_self_iff (I ^ n) _).mp (SModEq.sub_mem.mp (SModEq.comm.mp (hc i n))))
    Submodule.mem_top

private theorem submodule_eq_top_of_isIrreducible {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    {W : Submodule K V} (hW : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W) (hW0 : W ≠ ⊥) : W = ⊤ := by
  let Wmod : Submodule (MonoidAlgebra K G) ρ.asModule :=
    { carrier := {x | ρ.asModuleEquiv x ∈ W}, zero_mem' := by simp
      add_mem' hx hy := by simp only [Set.mem_ofPred_eq, map_add]; exact W.add_mem hx hy
      smul_mem' a x hx := by
        simp only [Set.mem_ofPred_eq] at hx ⊢; rw [Representation.asModuleEquiv_map_smul]
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ ihf ihg => rw [map_add, LinearMap.add_apply]; exact W.add_mem ihf ihg
        | single g c =>
          rw [show (ρ.asAlgebraHom (MonoidAlgebra.single g c)) (ρ.asModuleEquiv x) =
            c • ρ g (ρ.asModuleEquiv x) by simp [Representation.asAlgebraHom]]
          exact W.smul_mem c (hW g _ hx) }
  rcases (inferInstance : IsSimpleModule (MonoidAlgebra K G) ρ.asModule).eq_bot_or_eq_top Wmod
    with hbot | htop
  · refine absurd (eq_bot_iff.mpr fun v hv ↦ ?_) hW0
    have hv' : ρ.asModuleEquiv.symm v ∈ Wmod := by simpa [Wmod] using hv
    rw [hbot, Submodule.mem_bot] at hv'; simpa using congrArg ρ.asModuleEquiv hv'
  · exact eq_top_iff.mpr fun v _ ↦ by
      have hv' : ρ.asModuleEquiv.symm v ∈ Wmod := htop.symm ▸ trivial; simpa [Wmod] using hv'

private lemma length_quotient_comap_step {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Λ P Q : Submodule R V} (hPQ : P ≤ Q) (hQΛ : Q ≤ Λ) :
    Module.length R (↥Λ ⧸ P.comap Λ.subtype) =
      Module.length R (↥Q ⧸ P.comap Q.subtype) + Module.length R (↥Λ ⧸ Q.comap Λ.subtype) := by
  let φ : (↥Q ⧸ P.comap Q.subtype) →ₗ[R] (↥Λ ⧸ P.comap Λ.subtype) :=
    (P.comap Q.subtype).liftQ ((P.comap Λ.subtype).mkQ.comp (Submodule.inclusion hQΛ)) fun _ hx ↦
      LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
    induction q using Submodule.Quotient.induction_on with | H x =>
      change (Submodule.Quotient.mk ⟨x.1, hQΛ x.2⟩ : ↥Λ ⧸ P.comap Λ.subtype) = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq ⊢; exact hq
  have hex : Function.Exact φ (Submodule.factor (Submodule.comap_mono hPQ)) := by
    rw [LinearMap.exact_iff]; refine le_antisymm (fun q hq ↦ ?_) (fun _ ⟨q, hq⟩ ↦ hq ▸ ?_)
    · induction q using Submodule.Quotient.induction_on with | H z =>
        exact ⟨Submodule.Quotient.mk ⟨z.1,
          (Submodule.Quotient.mk_eq_zero (Q.comap Λ.subtype)).mp (LinearMap.mem_ker.mp hq)⟩, rfl⟩
    · induction q using Submodule.Quotient.induction_on with | H x =>
        exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (Q.comap Λ.subtype)).mpr x.2)
  exact Module.length_eq_add_of_exact φ _ hφ_inj (Submodule.factor_surjective _) hex

section RibetDVRHelpers
variable {R K G V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Group G] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V]

private theorem idealSmul_quotient_equiv (ρ : Representation K G V) {π : R} (hπ : π ≠ 0) {m : ℕ}
    (hpow : maximalIdeal R ^ m = Ideal.span {π}) {M N : Submodule R V} (hNM : N ≤ M)
    (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) (hN : ∀ g : G, ∀ x ∈ N, ρ g x ∈ N) :
    Nonempty ((latticeQuotientRep ρ hNM hM hN).Equiv
      (latticeQuotientRep ρ (Submodule.smul_mono le_rfl hNM)
        (pow_maximalIdeal_smul_stable ρ hM m) (pow_maximalIdeal_smul_stable ρ hN m))) := by
  let T := LinearMap.lsmul R V π
  have hsmul : ∀ L : Submodule R V, maximalIdeal R ^ m • L = L.map T :=
    fun L ↦ by rw [hpow, span_singleton_smul_eq_map_lsmul]
  have hT_inj : Function.Injective T := fun _ _ hxy ↦ smul_right_injective V
    (fun h0 ↦ hπ (IsFractionRing.injective R K (h0.trans (map_zero _).symm)))
    (by simpa [T, LinearMap.lsmul_apply, algebraMap_smul] using hxy)
  let φ := Submodule.mapQ (N.comap M.subtype)
    ((maximalIdeal R ^ m • N).comap (maximalIdeal R ^ m • M).subtype)
    (LinearMap.codRestrict _ (T.comp M.subtype) fun x ↦ hsmul M ▸ ⟨x.1, x.2, rfl⟩)
    fun x hx ↦ hsmul N ▸ ⟨x.1, hx, rfl⟩
  have hsurj : Function.Surjective φ := Quotient.ind fun z ↦ by
    obtain ⟨x, hx, hzx⟩ : ∃ x ∈ M, T x = z.1 := by simpa [hsmul M] using z.2
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, congrArg Submodule.Quotient.mk (Subtype.ext hzx)⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
    induction q using Submodule.Quotient.induction_on with | H x =>
      change (Submodule.Quotient.mk ⟨T x.1, _⟩ : ↥(maximalIdeal R ^ m • M) ⧸ _) = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq ⊢
      obtain ⟨y, hyN, hyx⟩ : T x.1 ∈ (N.map T : Submodule R V) := (hsmul N).symm ▸ hq
      change (x : V) ∈ N; rw [← hT_inj hyx]; exact hyN
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩) fun g ↦ ?_⟩
  ext x; apply congrArg Submodule.Quotient.mk; apply Subtype.ext; change π • ρ g x.1 = ρ g (π • x.1)
  rw [← algebraMap_smul K π x.1, ← algebraMap_smul K π (ρ g x.1), map_smul]

private structure RibetChainStep (ρ : Representation K G V) (Λ : Submodule R V)
    (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ) (m : ℕ) (A₁ : Submodule R V)
    (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁) (hlo : maximalIdeal R ^ m • Λ ≤ A₁) (hup : A₁ ≤ Λ) where
  prev : Submodule R V
  cur : Submodule R V
  hprev : ∀ g : G, ∀ x ∈ prev, ρ g x ∈ prev
  hcur : ∀ g : G, ∀ x ∈ cur, ρ g x ∈ cur
  hprev_lat : prev.IsFullLattice K
  hcur_lat : cur.IsFullLattice K
  hle : cur ≤ prev
  hpow_le : maximalIdeal R ^ m • prev ≤ cur
  hprev_le_Λ : prev ≤ Λ
  heq_left : Nonempty ((latticeQuotientRep ρ hle hprev hcur).Equiv
    (latticeQuotientRep ρ hup hΛ hA₁))
  heq_right : Nonempty ((latticeQuotientRep ρ hpow_le hcur
    (pow_maximalIdeal_smul_stable ρ hprev m)).Equiv
    (latticeQuotientRep ρ hlo hA₁ (pow_maximalIdeal_smul_stable ρ hΛ m)))

private noncomputable def ribetChainAdvance (ρ : Representation K G V) (Λ : Submodule R V)
    (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ) (m : ℕ) (A₁ : Submodule R V)
    (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁) (hlo : maximalIdeal R ^ m • Λ ≤ A₁) (hup : A₁ ≤ Λ)
    {π : R} (hπ0 : π ≠ 0) (hpow : maximalIdeal R ^ m = Ideal.span {π ^ m})
    (hnone : ∀ (Λ' B' : Submodule R V) (hΛ' : ∀ g : G, ∀ x ∈ Λ', ρ g x ∈ Λ')
      (hB' : ∀ g : G, ∀ x ∈ B', ρ g x ∈ B') (hB'_le : maximalIdeal R ^ m • Λ' ≤ B')
      (hB'_top : B' ≤ Λ'), Λ'.IsFullLattice K → Λ' ≤ Λ →
      Nonempty ((latticeQuotientRep ρ hB'_le hB'
        (pow_maximalIdeal_smul_stable ρ hΛ' m)).Equiv (latticeQuotientRep ρ hup hΛ hA₁)) →
      Nonempty ((latticeQuotientRep ρ hB'_top hΛ' hB').Equiv
        (latticeQuotientRep ρ hlo hA₁ (pow_maximalIdeal_smul_stable ρ hΛ m))) →
      ∃ s : (latticeQuotientRep ρ hB'_top hΛ' hB').IntertwiningMap
          (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R ^ m) Λ') hΛ'
            (pow_maximalIdeal_smul_stable ρ hΛ' m)),
        ∀ q, Submodule.factor (Submodule.comap_mono hB'_le) (s q) = q)
    (st : RibetChainStep ρ Λ hΛ m A₁ hA₁ hlo hup) :
    { st' : RibetChainStep ρ Λ hΛ m A₁ hA₁ hlo hup //
      st'.prev = st.cur ∧ st'.cur ⊔ (maximalIdeal R ^ m • st.prev) = st.cur } := by
  let I := maximalIdeal R ^ m; let Λ' := st.cur; let B' := I • st.prev; have hΛ' := st.hcur
  have hB' := pow_maximalIdeal_smul_stable ρ st.hprev m
  have hB'_le : I • Λ' ≤ B' := Submodule.smul_mono le_rfl st.hle
  have heqL : Nonempty ((latticeQuotientRep ρ hB'_le hB'
      (pow_maximalIdeal_smul_stable ρ hΛ' m)).Equiv (latticeQuotientRep ρ hup hΛ hA₁)) :=
    let ⟨e1⟩ := idealSmul_quotient_equiv ρ (pow_ne_zero m hπ0) hpow st.hle st.hprev hΛ'
    ⟨e1.symm.trans st.heq_left.some⟩
  have hex := hnone Λ' B' hΛ' hB' hB'_le st.hpow_le st.hcur_lat (st.hle.trans st.hprev_le_Λ)
    heqL st.heq_right
  let s := Classical.choose hex; have hs := Classical.choose_spec hex
  let qm := ((I • Λ').comap Λ'.subtype).mkQ
  let next : Submodule R V := ((LinearMap.range s.toLinearMap).comap qm).map Λ'.subtype
  have hnext_le : next ≤ Λ' := Submodule.map_subtype_le _ _
  have hnext_pow : I • Λ' ≤ next := fun x hx ↦ ⟨⟨x, ideal_pow_smul_le_self _ _ hx⟩, by
    change qm ⟨x, _⟩ ∈ LinearMap.range s.toLinearMap
    rw [show qm ⟨x, _⟩ = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Submodule.zero_mem _, rfl⟩
  have hnext_stab : ∀ g : G, ∀ x ∈ next, ρ g x ∈ next := by
    rintro g x ⟨⟨y, hy⟩, ⟨q₀, hq₀⟩, hyx⟩
    refine ⟨⟨ρ g y, hΛ' g y hy⟩, ⟨latticeQuotientRep ρ st.hpow_le hΛ' hB' g q₀, ?_⟩, ?_⟩
    · have hint := congrArg (fun φ ↦ φ q₀) (s.2 g)
      change s.toLinearMap (latticeQuotientRep ρ st.hpow_le hΛ' hB' g q₀) = latticeQuotientRep ρ
        (ideal_pow_smul_le_self I Λ') hΛ' (pow_maximalIdeal_smul_stable ρ hΛ' m) g
        (s.toLinearMap q₀) at hint
      rw [hint, hq₀]; rfl
    · change ρ g (Λ'.subtype ⟨y, hy⟩) = ρ g x; rw [hyx]
  have hnext_sup : next ⊔ B' = Λ' := by
    refine le_antisymm (sup_le hnext_le st.hpow_le) fun x hx ↦ ?_
    let q₀ := Submodule.factor (Submodule.comap_mono hB'_le) (qm ⟨x, hx⟩)
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := Submodule.Quotient.mk_surjective _ (s q₀)
    have hxy : x - y ∈ B' := (Submodule.Quotient.mk_eq_zero (B'.comap Λ'.subtype)).mp (by
      change Submodule.factor (Submodule.comap_mono hB'_le) (qm (⟨x, hx⟩ - ⟨y, hy⟩)) = 0
      rw [map_sub, map_sub, show qm ⟨y, hy⟩ = s q₀ from hy_eq, hs q₀, sub_self])
    rw [show x = y + (x - y) by abel]
    exact Submodule.add_mem_sup ⟨⟨y, hy⟩, ⟨q₀, hy_eq.symm⟩, rfl⟩ hxy
  have hnext_inf : next ⊓ B' = I • Λ' := by
    refine le_antisymm ?_ (le_inf hnext_pow hB'_le)
    rintro x ⟨⟨⟨y, hy⟩, ⟨q₀, hq₀⟩, rfl⟩, hxB'⟩
    have hq₀0 : q₀ = 0 := by
      have hfac : Submodule.factor (Submodule.comap_mono hB'_le) (s q₀) = 0 := by
        rw [show s q₀ = Submodule.Quotient.mk ⟨y, hy⟩ from hq₀]
        exact (Submodule.Quotient.mk_eq_zero (B'.comap Λ'.subtype)).mpr hxB'
      rwa [hs q₀] at hfac
    rw [hq₀0, map_zero] at hq₀
    exact (Submodule.Quotient.mk_eq_zero ((I • Λ').comap Λ'.subtype)).mp hq₀.symm
  have hnext_lat : next.IsFullLattice K := have := st.hcur_lat; isFullLattice_of_pow_smul_le
    (r := π ^ m) (pow_ne_zero m hπ0)
    (by simpa only [← Submodule.ideal_span_singleton_smul, ← hpow] using hnext_pow) hnext_le
  have heqL' : Nonempty ((latticeQuotientRep ρ hnext_le hΛ' hnext_stab).Equiv
      (latticeQuotientRep ρ hup hΛ hA₁)) :=
    let ⟨e1⟩ := secondIso_quotient_equiv ρ st.hpow_le hnext_le (by rw [sup_comm, hnext_sup])
      hB' hnext_stab hΛ'
    let ⟨e2⟩ := quotEquiv_rep_of_eq ρ inf_le_left hB'_le (by rw [inf_comm, hnext_inf]) hB'
      (fun g x hx ↦ ⟨hB' g x hx.1, hnext_stab g x hx.2⟩) (pow_maximalIdeal_smul_stable ρ hΛ' m)
    ⟨e1.symm.trans (e2.trans heqL.some)⟩
  have heqR' : Nonempty ((latticeQuotientRep ρ hnext_pow hnext_stab
      (pow_maximalIdeal_smul_stable ρ hΛ' m)).Equiv
      (latticeQuotientRep ρ hlo hA₁ (pow_maximalIdeal_smul_stable ρ hΛ m))) :=
    let ⟨e1⟩ := secondIso_quotient_equiv ρ hnext_le st.hpow_le hnext_sup hnext_stab hB' hΛ'
    let ⟨e2⟩ := quotEquiv_rep_of_eq ρ inf_le_left hnext_pow hnext_inf hnext_stab
      (fun g x hx ↦ ⟨hnext_stab g x hx.1, hB' g x hx.2⟩) (pow_maximalIdeal_smul_stable ρ hΛ' m)
    ⟨e2.symm.trans (e1.trans st.heq_right.some)⟩
  exact ⟨⟨Λ', next, hΛ', hnext_stab, st.hcur_lat, hnext_lat, hnext_le, hnext_pow,
    st.hle.trans st.hprev_le_Λ, heqL', heqR'⟩, rfl, hnext_sup⟩
end RibetDVRHelpers

/-- **Complete-DVR Ribet Extension Lemma (Arbitrary Congruence Level `𝔪^m`)**: over a complete
DVR `R`, given an irreducible representation `ρ` and `A₁` strictly between `𝔪^m • Λ` and `Λ`,
yields `Λ' ≤ Λ` and `B'` realizing a non-split extension
`0 → Λ ⧸ A₁ → Λ' ⧸ 𝔪^m Λ' → A₁ ⧸ 𝔪^m Λ → 0`. -/
theorem exists_nonsplit_lattice_extension_of_isIrreducible
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (m : ℕ) (hm : 0 < m)
    (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
    (hlo : maximalIdeal R ^ m • Λ ≤ A₁) (hup : A₁ ≤ Λ)
    (hne_top : A₁ ≠ Λ) (hne_bot : A₁ ≠ maximalIdeal R ^ m • Λ) :
    ∃ (Λ' B' : Submodule R V) (hΛ' : ∀ g : G, ∀ x ∈ Λ', ρ g x ∈ Λ')
      (hB' : ∀ g : G, ∀ x ∈ B', ρ g x ∈ B')
      (hB'_le : maximalIdeal R ^ m • Λ' ≤ B') (hB'_top : B' ≤ Λ'),
      Λ'.IsFullLattice K ∧ Λ' ≤ Λ ∧
      Nonempty ((latticeQuotientRep ρ hB'_le hB'
        (pow_maximalIdeal_smul_stable ρ hΛ' m)).Equiv
        (latticeQuotientRep ρ hup hΛ hA₁)) ∧
      Nonempty ((latticeQuotientRep ρ hB'_top hΛ' hB').Equiv
        (latticeQuotientRep ρ hlo hA₁ (pow_maximalIdeal_smul_stable ρ hΛ m))) ∧
      ¬ ∃ s : (latticeQuotientRep ρ hB'_top hΛ' hB').IntertwiningMap
          (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R ^ m) Λ') hΛ'
            (pow_maximalIdeal_smul_stable ρ hΛ' m)),
        ∀ q, Submodule.factor (Submodule.comap_mono hB'_le) (s q) = q := by
  by_contra hnone; push Not at hnone; let I := maximalIdeal R ^ m
  obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible R; have hπ0 := hπ_irr.ne_zero
  have hpow : maximalIdeal R ^ m = Ideal.span {π ^ m} := by
    rw [hπ_irr.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hA₁_lat : A₁.IsFullLattice K := isFullLattice_of_pow_smul_le (r := π ^ m) (pow_ne_zero m hπ0)
    (by simpa only [← Submodule.ideal_span_singleton_smul, ← hpow] using hlo) hup
  let step0 : RibetChainStep ρ Λ hΛ m A₁ hA₁ hlo hup :=
    ⟨Λ, A₁, hΛ, hA₁, ‹_›, hA₁_lat, hup, hlo, le_rfl, ⟨.refl _⟩, ⟨.refl _⟩⟩
  let adv := ribetChainAdvance ρ Λ hΛ m A₁ hA₁ hlo hup hπ0 hpow hnone
  let chain : ℕ → RibetChainStep ρ Λ hΛ m A₁ hA₁ hlo hup := Nat.rec step0 fun _ st ↦ (adv st).1
  let X : ℕ → Submodule R V := fun k ↦ Nat.casesOn k Λ fun n ↦ (chain n).cur
  have hX_prev : ∀ k, (chain k).prev = X k := fun k ↦ by
    induction k with | zero => rfl | succ k _ => exact (adv (chain k)).2.1
  have hX_stab : ∀ k g x, x ∈ X k → ρ g x ∈ X k := fun k ↦ Nat.casesOn k hΛ fun n ↦ (chain n).hcur
  have hX_le : ∀ k, X (k + 1) ≤ X k := fun k ↦ by rw [← hX_prev k]; exact (chain k).hle
  have hX_le_Λ : ∀ k, X k ≤ Λ := fun k ↦
    Nat.casesOn k le_rfl fun n ↦ (chain n).hle.trans (chain n).hprev_le_Λ
  have hX_pow_step : ∀ k, I • X k ≤ X (k + 1) :=
    fun k ↦ by rw [← hX_prev k]; exact (chain k).hpow_le
  have hX_pow_le : ∀ k, maximalIdeal R ^ (k * m) • Λ ≤ X k := fun k ↦ by
    induction k with | zero => simp [X] | succ k ih =>
      rw [Nat.succ_mul, add_comm, pow_add, mul_smul]
      exact (Submodule.smul_mono le_rfl ih).trans (hX_pow_step k)
  have hX_sup : ∀ k, X (k + 1) ⊔ (maximalIdeal R ^ (k * m) • Λ) = X k := fun k ↦ by
    induction k with
    | zero => rw [Nat.zero_mul, pow_zero, one_smul]; exact sup_eq_right.mpr hup
    | succ k ih =>
      refine le_antisymm (sup_le (hX_le (k + 1)) (hX_pow_le (k + 1))) ?_
      have hadv : X (k + 2) ⊔ (I • X k) = X (k + 1) := by
        have h2 := (adv (chain k)).2.2
        change X (k + 2) ⊔ (I • (chain k).prev) = X (k + 1) at h2; rwa [hX_prev k] at h2
      calc X (k + 1) = X (k + 2) ⊔ (I • X k) := hadv.symm
        _ = X (k + 2) ⊔ (I • (X (k + 1) ⊔ (maximalIdeal R ^ (k * m) • Λ))) := by rw [ih]
        _ ≤ X (k + 2) ⊔ (maximalIdeal R ^ ((k + 1) * m) • Λ) := by
          rw [Submodule.smul_sup]
          refine sup_le le_sup_left (sup_le ((hX_pow_step (k + 1)).trans le_sup_left) ?_)
          rw [← mul_smul, ← pow_add, add_comm m (k * m), ← Nat.succ_mul]; exact le_sup_right
  obtain ⟨x₁, hx₁_A₁, hx₁_not⟩ : ∃ x₁ ∈ A₁, x₁ ∉ I • Λ := by
    by_contra hsub; push Not at hsub; exact hne_bot (le_antisymm hsub hlo)
  let seqStep : ∀ (k : ℕ) (x : Λ), (x : V) ∈ X (k + 1) → { y : Λ // (y : V) ∈ X (k + 2) ∧
        y - x ∈ maximalIdeal R ^ ((k + 1) * m) • (⊤ : Submodule R Λ) } := fun k x hx ↦ by
    have hx_sup := Submodule.mem_sup.mp ((hX_sup (k + 1)).symm ▸ hx)
    let y₀ := Classical.choose hx_sup; let hy₀ := Classical.choose_spec hx_sup
    let z₀ := Classical.choose hy₀.2; let hz₀ := Classical.choose_spec hy₀.2
    refine ⟨⟨y₀, hX_le_Λ (k + 2) hy₀.1⟩, hy₀.1, (Submodule.mem_smul_top_iff _ Λ _).mpr ?_⟩
    change y₀ - (x : V) ∈ maximalIdeal R ^ ((k + 1) * m) • Λ
    rw [show y₀ - (x : V) = -z₀ by rw [← hz₀.2]; abel]; exact Submodule.neg_mem _ hz₀.1
  let seqPair : ∀ k : ℕ, { x : Λ // (x : V) ∈ X (k + 1) } :=
    Nat.rec ⟨⟨x₁, hup hx₁_A₁⟩, hx₁_A₁⟩ fun k p ↦ ⟨(seqStep k p.1 p.2).1, (seqStep k p.1 p.2).2.1⟩
  have hdiff_le : ∀ {a b : ℕ}, a ≤ b → (seqPair b).1 - (seqPair a).1 ∈
      maximalIdeal R ^ ((a + 1) * m) • (⊤ : Submodule R Λ) := fun {a b} hab ↦ by
    induction b, hab using Nat.le_induction with | base => simp | succ b hab ih =>
      have h1 := Submodule.smul_mono (Ideal.pow_le_pow_right
        (Nat.mul_le_mul_right m (Nat.add_le_add_right hab 1))) le_rfl
        (seqStep b (seqPair b).1 (seqPair b).2).2.2
      simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h1 ih
  have hcauchy : ∀ {a b : ℕ}, a ≤ b → (seqPair b).1 - (seqPair a).1 ∈
      maximalIdeal R ^ a • (⊤ : Submodule R Λ) := fun hab ↦ Submodule.smul_mono
    (Ideal.pow_le_pow_right (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hm))) le_rfl
    (hdiff_le hab)
  have := Submodule.IsLattice.finite (A := K) (M := Λ)
  have := Submodule.IsLattice.free (K := K) (M := Λ)
  obtain ⟨lim, hlim⟩ := precomplete_of_finite_free (maximalIdeal R) (fun k ↦ (seqPair k).1) hcauchy
  have hlim_mem : ∀ k : ℕ, (lim : V) ∈ X (k + 1) := fun k ↦ by
    have hdiff := Submodule.add_mem _ (hlim ((k + 1) * m))
      (hdiff_le (le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right (k + 1) hm)))
    rw [sub_add_sub_cancel] at hdiff
    simpa only [Submodule.coe_sub, sub_add_cancel] using (X (k + 1)).add_mem (hX_pow_le (k + 1)
      ((Submodule.mem_smul_top_iff _ Λ (lim - (seqPair k).1)).mp hdiff)) (seqPair k).2
  have hlim_ne : (lim : V) ≠ 0 := fun h0 ↦ by
    have hdiff := Submodule.add_mem _ (hlim m) (by simpa using hdiff_le (Nat.zero_le m))
    rw [sub_add_sub_cancel] at hdiff
    have hdiff_V : (lim : V) - x₁ ∈ maximalIdeal R ^ m • Λ :=
      (Submodule.mem_smul_top_iff _ Λ (lim - (seqPair 0).1)).mp hdiff
    rw [h0, zero_sub] at hdiff_V; exact hx₁_not (by simpa using Submodule.neg_mem _ hdiff_V)
  let W_R : Submodule R V := ⨅ k : ℕ, X k
  let W : Submodule K V := Submodule.span K (W_R : Set V)
  have hW_stab : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W := fun g x hx ↦ Submodule.span_induction
    (fun y hy ↦ Submodule.subset_span ((Submodule.mem_iInf _).mpr fun k ↦
      hX_stab k g y ((Submodule.mem_iInf _).mp hy k))) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact W.add_mem ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact W.smul_mem c ha) hx
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hlim_ne ((Submodule.mem_bot K).mp (hbot ▸
    Submodule.subset_span ((Submodule.mem_iInf _).mpr fun k ↦ Nat.casesOn k lim.2 hlim_mem)))
  have hW_R_fg : W_R.FG := by
    have : IsNoetherian R Λ := isNoetherian_of_isNoetherianRing_of_finite R Λ
    have hmap : (W_R.comap Λ.subtype).map Λ.subtype = W_R := by
      ext x; simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_comap]
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, iInf_le X 0 hx⟩, hx, rfl⟩⟩
    exact hmap ▸ (IsNoetherian.noetherian (W_R.comap Λ.subtype)).map _
  let hW_R_full : W_R.IsFullLattice K :=
    { toIsLattice := Submodule.IsLattice.of_fg K hW_R_fg
      span_eq_top := submodule_eq_top_of_isIrreducible ρ hW_stab hW_ne }
  obtain ⟨N, hN_pow⟩ := Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le (R := R) (K := K)
    W_R (Submodule.IsLattice.fg (A := K) (M := Λ))
  have hlen_upper : ∀ k, Module.length R (Λ ⧸ (X k).comap Λ.subtype) ≤
      (N : ℕ∞) * Module.finrank R Λ := fun k ↦
    (length_quotient_pow_maximalIdeal_of_free (R := R) (L := Λ) N) ▸
      Module.length_le_of_surjective _ (Submodule.factor_surjective (Submodule.smul_le.mpr
        fun r hr ⟨x, hx⟩ _ ↦ (Submodule.mem_iInf _).mp (hN_pow (Submodule.smul_mem_smul hr hx)) k))
  have hquot_pos : 1 ≤ Module.length R (Λ ⧸ A₁.comap Λ.subtype) := by
    have hpos : 0 < Module.length R (Λ ⧸ A₁.comap Λ.subtype) := by
      rw [Module.length_pos_iff]
      obtain ⟨x, hxΛ, hxA₁⟩ : ∃ x ∈ Λ, x ∉ A₁ := by
        by_contra hsub; push Not at hsub; exact hne_top (le_antisymm hup hsub)
      exact ⟨⟨Submodule.Quotient.mk ⟨x, hxΛ⟩, 0, fun h0 ↦
        hxA₁ ((Submodule.Quotient.mk_eq_zero (A₁.comap Λ.subtype)).mp h0)⟩⟩
    cases hlen : Module.length R (Λ ⧸ A₁.comap Λ.subtype) with
    | top => exact le_top | coe n => rw [hlen] at hpos; exact Nat.cast_le.mpr (Nat.cast_pos.mp hpos)
  have hlen_lower : ∀ k : ℕ, (k : ℕ∞) ≤ Module.length R (Λ ⧸ (X k).comap Λ.subtype) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      have hstep := length_quotient_comap_step (hX_le k) (hX_le_Λ k)
      rw [← hX_prev k] at hstep ih; rcases (chain k).heq_left with ⟨e_step⟩
      rw [hstep, e_step.toLinearEquiv.length_eq, Nat.cast_succ, add_comm]
      exact add_le_add hquot_pos ih
  have hfin_nat : ((N * Module.finrank R Λ + 1 : ℕ) : ℕ∞) ≤
      ((N * Module.finrank R Λ : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_mul] using (hlen_lower _).trans (hlen_upper _)
  rw [Nat.cast_le] at hfin_nat; omega

/-- The maximal ideal preserves `G`-stability of an `R`-submodule `M ≤ V`. -/
theorem maximalIdeal_smul_stable
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Group G]
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) {M : Submodule R V}
    (hM : ∀ g : G, ∀ x ∈ M, ρ g x ∈ M) :
    ∀ g : G, ∀ x ∈ maximalIdeal R • M, ρ g x ∈ maximalIdeal R • M := by
  simpa only [pow_one] using pow_maximalIdeal_smul_stable ρ hM 1

/-- **Complete-DVR Ribet Extension Lemma (Mod `𝔪` Case)**: `m = 1` specialization of
`exists_nonsplit_lattice_extension_of_isIrreducible`. -/
theorem exists_nonsplit_mod_maximalIdeal_extension_of_isIrreducible
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K]
    (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
    (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ)
    (hne_top : A₁ ≠ Λ) (hne_bot : A₁ ≠ maximalIdeal R • Λ) :
    ∃ (Λ' B' : Submodule R V) (hΛ' : ∀ g : G, ∀ x ∈ Λ', ρ g x ∈ Λ')
      (hB' : ∀ g : G, ∀ x ∈ B', ρ g x ∈ B')
      (hB'_le : maximalIdeal R • Λ' ≤ B') (hB'_top : B' ≤ Λ'),
      Λ'.IsFullLattice K ∧ Λ' ≤ Λ ∧
      Nonempty ((latticeQuotientRep ρ hB'_le hB'
        (maximalIdeal_smul_stable ρ hΛ')).Equiv
        (latticeQuotientRep ρ hup hΛ hA₁)) ∧
      Nonempty ((latticeQuotientRep ρ hB'_top hΛ' hB').Equiv
        (latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ))) ∧
      ¬ ∃ s : (latticeQuotientRep ρ hB'_top hΛ' hB').IntertwiningMap
          (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ') hΛ'
            (maximalIdeal_smul_stable ρ hΛ')),
        ∀ q, Submodule.factor (Submodule.comap_mono hB'_le) (s q) = q := by
  obtain ⟨Λ', B', hΛ', hB', hB'_le, hB'_top, hlat, hleΛ, ⟨eL⟩, ⟨eR⟩, hns⟩ :=
    exists_nonsplit_lattice_extension_of_isIrreducible ρ Λ hΛ 1 one_pos A₁ hA₁
      (by simpa only [pow_one] using hlo) hup hne_top (by simpa only [pow_one] using hne_bot)
  have hB'_le1 : maximalIdeal R • Λ' ≤ B' := by simpa only [pow_one] using hB'_le
  refine ⟨Λ', B', hΛ', hB', hB'_le1, hB'_top, hlat, hleΛ, ?_, ?_, ?_⟩
  · exact ⟨(quotEquiv_rep_of_eq ρ hB'_le1 hB'_le (congrArg (· • Λ') (pow_one (maximalIdeal R)).symm)
      hB' (maximalIdeal_smul_stable ρ hΛ') (pow_maximalIdeal_smul_stable ρ hΛ' 1)).some.trans eL⟩
  · exact ⟨eR.trans (quotEquiv_rep_of_eq ρ (by simpa only [pow_one] using hlo) hlo
      (congrArg (· • Λ) (pow_one (maximalIdeal R))) hA₁ (pow_maximalIdeal_smul_stable ρ hΛ 1)
      (maximalIdeal_smul_stable ρ hΛ)).some⟩
  · rintro ⟨s, hs⟩; apply hns
    let qEq := Submodule.quotEquivOfEq ((maximalIdeal R • Λ').comap Λ'.subtype)
      ((maximalIdeal R ^ 1 • Λ').comap Λ'.subtype)
      (congrArg (·.comap Λ'.subtype) (congrArg (· • Λ') (pow_one (maximalIdeal R)).symm))
    have hz : ∀ g z, qEq (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ') hΛ'
        (maximalIdeal_smul_stable ρ hΛ') g z) = latticeQuotientRep ρ
        (ideal_pow_smul_le_self (maximalIdeal R ^ 1) Λ') hΛ'
        (pow_maximalIdeal_smul_stable ρ hΛ' 1) g (qEq z) := fun _ ↦ Quotient.ind fun _ ↦ rfl
    have hfac : ∀ z : ↥Λ' ⧸ (maximalIdeal R • Λ').comap Λ'.subtype,
        Submodule.factor (Submodule.comap_mono hB'_le) (qEq z) =
        Submodule.factor (Submodule.comap_mono hB'_le1) z := Quotient.ind fun _ ↦ rfl
    refine ⟨{ toLinearMap := qEq.toLinearMap.comp s.toLinearMap
              isIntertwining' g := LinearMap.ext fun x ↦
                (congrArg (fun φ ↦ qEq (φ x)) (s.isIntertwining' g)).trans (hz g (s x)) },
      fun q ↦ (hfac (s q)).trans (hs q)⟩

section SemisimplificationHelpers
variable {R K G V W₁ W₂ : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Group G]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] [AddCommGroup W₁] [Module R W₁]
  [AddCommGroup W₂] [Module R W₂]

private lemma semisimple_sub_of_prod_equiv (ρ : Representation K G V) (Λ : Submodule R V)
    (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ) (ρ₁ : Representation R G W₁) (ρ₂ : Representation R G W₂)
    (e : (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
      (maximalIdeal_smul_stable ρ hΛ)).Equiv (ρ₁.prod ρ₂)) :
    ∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
      (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
      Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv ρ₁) ∧
      Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv ρ₂) := by
  let mΛ := maximalIdeal R • Λ; let qΛ := mΛ.comap Λ.subtype
  let A₁ : Submodule R V :=
    (((LinearMap.range (LinearMap.inr R W₁ W₂)).comap e.toLinearMap).comap qΛ.mkQ).map Λ.subtype
  have hmem : ∀ x, x ∈ A₁ ↔ ∃ hx : x ∈ Λ, (e (Submodule.Quotient.mk ⟨x, hx⟩)).1 = 0 := by
    intro x; constructor
    · rintro ⟨y, ⟨_, hw₂⟩, hyx⟩; refine ⟨hyx ▸ y.2, ?_⟩
      rw [show (⟨x, hyx ▸ y.2⟩ : Λ) = y from Subtype.ext hyx.symm]
      change (e.toLinearMap (qΛ.mkQ y)).1 = 0; rw [← hw₂]; rfl
    · rintro ⟨hx, h0⟩
      exact ⟨⟨x, hx⟩, ⟨(e (Submodule.Quotient.mk ⟨x, hx⟩)).2, by ext <;> [exact h0.symm; rfl]⟩, rfl⟩
  have hlo : mΛ ≤ A₁ := fun x hx ↦ (hmem x).mpr ⟨ideal_pow_smul_le_self _ _ hx, by
    rw [show (Submodule.Quotient.mk ⟨x, ideal_pow_smul_le_self _ _ hx⟩ : Λ ⧸ qΛ) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero, Prod.fst_zero]⟩
  have hup : A₁ ≤ Λ := Submodule.map_subtype_le _ _
  have hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁ := fun g x hx ↦ by
    rcases (hmem x).mp hx with ⟨hxΛ, h0⟩; refine (hmem (ρ g x)).mpr ⟨hΛ g x hxΛ, ?_⟩
    have heq := congrArg (fun φ ↦ φ (Submodule.Quotient.mk ⟨x, hxΛ⟩)) (e.isIntertwining' g)
    change e (Submodule.Quotient.mk ⟨ρ g x, hΛ g x hxΛ⟩) =
      (ρ₁.prod ρ₂) g (e (Submodule.Quotient.mk ⟨x, hxΛ⟩)) at heq
    rw [heq]; change ρ₁ g (e (Submodule.Quotient.mk ⟨x, hxΛ⟩)).1 = 0; rw [h0, map_zero]
  let φ₁ : Λ →ₗ[R] W₁ := (LinearMap.fst R W₁ W₂).comp (e.toLinearMap.comp qΛ.mkQ)
  have hker₁ : LinearMap.ker φ₁ = A₁.comap Λ.subtype := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_comap]; change φ₁ x = 0 ↔ x.1 ∈ A₁
    rw [hmem x.1]; exact ⟨fun h0 ↦ ⟨x.2, h0⟩, fun ⟨_, h0⟩ ↦ h0⟩
  have hsurj₁ : Function.Surjective φ₁ := fun w₁ ↦ by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e.symm (w₁, 0))
    exact ⟨x, by change (e (qΛ.mkQ x)).1 = w₁; rw [Submodule.mkQ_apply, hx, e.apply_symm_apply]⟩
  let φ₂ : A₁ →ₗ[R] W₂ :=
    (LinearMap.snd R W₁ W₂).comp (e.toLinearMap.comp (qΛ.mkQ.comp (Submodule.inclusion hup)))
  have hker₂ : LinearMap.ker φ₂ = mΛ.comap A₁.subtype := by
    ext ⟨x, hx⟩; rw [LinearMap.mem_ker, Submodule.mem_comap]; constructor
    · intro h2; have he0 : e (qΛ.mkQ ⟨x, hup hx⟩) = 0 := Prod.ext ((hmem x).mp hx).2 h2
      exact (Submodule.Quotient.mk_eq_zero qΛ).mp (e.injective (he0.trans (map_zero e).symm))
    · intro h0; change (e (Submodule.Quotient.mk ⟨x, hup hx⟩)).2 = 0
      rw [show (Submodule.Quotient.mk ⟨x, hup hx⟩ : Λ ⧸ qΛ) = 0 from
        (Submodule.Quotient.mk_eq_zero qΛ).mpr h0, map_zero, Prod.snd_zero]
  have hsurj₂ : Function.Surjective φ₂ := fun w₂ ↦ by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e.symm (0, w₂))
    refine ⟨⟨x.1, (hmem x.1).mpr ⟨x.2, by
      change (e (Submodule.Quotient.mk x)).1 = 0; rw [hx, e.apply_symm_apply]⟩⟩,
      by change (e (Submodule.Quotient.mk x)).2 = w₂; rw [hx, e.apply_symm_apply]⟩
  let eq₁ := (Submodule.quotEquivOfEq _ _ hker₁.symm).trans (φ₁.quotKerEquivOfSurjective hsurj₁)
  let eq₂ := (Submodule.quotEquivOfEq _ _ hker₂.symm).trans (φ₂.quotKerEquivOfSurjective hsurj₂)
  refine ⟨A₁, hA₁, hlo, hup, ⟨Representation.Equiv.mk eq₁ fun g ↦ ?_⟩,
    ⟨Representation.Equiv.mk eq₂ fun g ↦ ?_⟩⟩
  · ext x; exact congrArg (fun φ ↦ (φ (Submodule.Quotient.mk x)).1) (e.isIntertwining' g)
  · ext ⟨x, hx⟩
    exact congrArg (fun φ ↦ (φ (Submodule.Quotient.mk ⟨x, hup hx⟩)).2) (e.isIntertwining' g)

private lemma prod_equiv_of_quotient_splitting (ρ : Representation K G V) (Λ : Submodule R V)
    (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ) (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
    (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ) {ρ₁ : Representation R G W₁}
    {ρ₂ : Representation R G W₂}
    (e₁ : (latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv ρ₁)
    (e₂ : (latticeQuotientRep ρ hup hΛ hA₁).Equiv ρ₂)
    (s : (latticeQuotientRep ρ hup hΛ hA₁).IntertwiningMap
      (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
        (maximalIdeal_smul_stable ρ hΛ)))
    (hs : ∀ q, Submodule.factor (Submodule.comap_mono hlo) (s q) = q) :
    Nonempty ((latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
      (maximalIdeal_smul_stable ρ hΛ)).Equiv (ρ₁.prod ρ₂)) := by
  let mΛ := maximalIdeal R • Λ
  let q₀ := latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
    (maximalIdeal_smul_stable ρ hΛ)
  let q₁ := latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)
  let q₂ := latticeQuotientRep ρ hup hΛ hA₁
  let p : (↥Λ ⧸ mΛ.comap Λ.subtype) →ₗ[R] (↥Λ ⧸ A₁.comap Λ.subtype) :=
    Submodule.factor (Submodule.comap_mono hlo)
  let i := Submodule.mapQ (mΛ.comap A₁.subtype) (mΛ.comap Λ.subtype) (Submodule.inclusion hup)
    fun _ hx ↦ hx
  let fromP : ((A₁ ⧸ mΛ.comap A₁.subtype) × (Λ ⧸ A₁.comap Λ.subtype)) →ₗ[R]
      (Λ ⧸ mΛ.comap Λ.subtype) :=
    { toFun uv := i uv.1 + s uv.2, map_add' _ _ := by simp [map_add]; abel
      map_smul' _ _ := by simp [map_smul, smul_add] }
  have hpi : ∀ u, p (i u) = 0 := Quotient.ind fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr x.2
  have hinj : Function.Injective fromP := (injective_iff_map_eq_zero _).mpr fun ⟨u, v⟩ h ↦ by
    have hv0 : v = 0 := by
      have hph := congrArg p h
      rwa [show fromP (u, v) = i u + s v from rfl, map_add, hpi u, zero_add, hs v] at hph
    subst hv0; simp only [fromP, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero] at h
    refine Prod.ext ?_ rfl
    induction u using Submodule.Quotient.induction_on with | H x =>
      change (Submodule.Quotient.mk ⟨x.1, hup x.2⟩ : Λ ⧸ mΛ.comap Λ.subtype) = 0 at h
      rw [Submodule.Quotient.mk_eq_zero] at h; exact (Submodule.Quotient.mk_eq_zero _).mpr h
  have hsurj : Function.Surjective fromP := fun q ↦ by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q - s (p q))
    have hxA₁ : x.1 ∈ A₁ := by
      have hp0 : p (q - s (p q)) = 0 := by rw [map_sub, hs (p q), sub_self]
      rw [← hx] at hp0; exact (Submodule.Quotient.mk_eq_zero (A₁.comap Λ.subtype)).mp hp0
    refine ⟨(Submodule.Quotient.mk ⟨x.1, hxA₁⟩, p q), ?_⟩
    change i (Submodule.Quotient.mk ⟨x.1, hxA₁⟩) + s (p q) = q
    rw [show i (Submodule.Quotient.mk ⟨x.1, hxA₁⟩) = Submodule.Quotient.mk x from rfl, hx,
      sub_add_cancel]
  let eq₁₂ : (q₁.prod q₂).Equiv q₀ :=
    Representation.Equiv.mk (LinearEquiv.ofBijective fromP ⟨hinj, hsurj⟩) fun g ↦ by
      apply LinearMap.ext; rintro ⟨u, v⟩
      have hsg := congrArg (fun φ ↦ φ v) (s.isIntertwining' g)
      have hig : i (q₁ g u) = q₀ g (i u) := by
        induction u using Submodule.Quotient.induction_on with | H _ => rfl
      change i (q₁ g u) + s (q₂ g v) = q₀ g (i u + s v); rw [map_add, hig]; exact congrArg _ hsg
  let eq₃₄ : (q₁.prod q₂).Equiv (ρ₁.prod ρ₂) :=
    Representation.Equiv.mk (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) fun g ↦
      LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext (congrArg (fun φ ↦ φ u) (e₁.isIntertwining' g))
        (congrArg (fun φ ↦ φ v) (e₂.isIntertwining' g))
  exact ⟨eq₁₂.symm.trans eq₃₄⟩
end SemisimplificationHelpers

private lemma nonsplit_mod_maximalIdeal_of_graded {R K G V W₁ W₂ : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G] [AddCommGroup V] [Module R V]
    [Module K V] [IsScalarTower R K V] [AddCommGroup W₁] [Module R W₁] [Nontrivial W₁]
    [AddCommGroup W₂] [Module R W₂] [Nontrivial W₂] (ρ : Representation K G V)
    [Representation.IsIrreducible ρ] (Λ : Submodule R V) [Λ.IsFullLattice K]
    (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ) (ρ₁ : Representation R G W₁) (ρ₂ : Representation R G W₂)
    (h1 : ∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
      (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
      Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv ρ₁) ∧
      Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv ρ₂)) :
    ∃ (Λ' B' : Submodule R V) (hΛ' : ∀ g : G, ∀ x ∈ Λ', ρ g x ∈ Λ')
      (hB' : ∀ g : G, ∀ x ∈ B', ρ g x ∈ B')
      (hB'_le : maximalIdeal R • Λ' ≤ B') (hB'_top : B' ≤ Λ'),
      Λ'.IsFullLattice K ∧ Λ' ≤ Λ ∧
      Nonempty ((latticeQuotientRep ρ hB'_le hB' (maximalIdeal_smul_stable ρ hΛ')).Equiv ρ₁) ∧
      Nonempty ((latticeQuotientRep ρ hB'_top hΛ' hB').Equiv ρ₂) ∧
      ¬ ∃ s : (latticeQuotientRep ρ hB'_top hΛ' hB').IntertwiningMap
          (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ') hΛ'
            (maximalIdeal_smul_stable ρ hΛ')),
        ∀ q, Submodule.factor (Submodule.comap_mono hB'_le) (s q) = q := by
  rcases h1 with ⟨A₁, hA₁, hlo, hup, ⟨e₁⟩, ⟨e₂⟩⟩
  have hne_top : A₁ ≠ Λ := fun h ↦ by
    have : Subsingleton (Λ ⧸ A₁.comap Λ.subtype) := Submodule.Quotient.subsingleton_iff.mpr
      (eq_top_iff.mpr fun x _ ↦ by change (x : V) ∈ A₁; rw [h]; exact x.2)
    exact not_subsingleton W₁ e₁.toLinearEquiv.symm.injective.subsingleton
  have hne_bot : A₁ ≠ maximalIdeal R • Λ := fun h ↦ by
    have : Subsingleton (A₁ ⧸ (maximalIdeal R • Λ).comap A₁.subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr
        (eq_top_iff.mpr fun x _ ↦ by change (x : V) ∈ maximalIdeal R • Λ; rw [← h]; exact x.2)
    exact not_subsingleton W₂ e₂.toLinearEquiv.symm.injective.subsingleton
  obtain ⟨Λ', B', hΛ', hB', hB'_le, hB'_top, hlat, hleΛ, ⟨f₁⟩, ⟨f₂⟩, hns⟩ :=
    exists_nonsplit_mod_maximalIdeal_extension_of_isIrreducible ρ Λ hΛ A₁ hA₁ hlo hup
      hne_top hne_bot
  exact ⟨Λ', B', hΛ', hB', hB'_le, hB'_top, hlat, hleΛ, ⟨f₁.trans e₁⟩, ⟨f₂.trans e₂⟩, hns⟩

/-- **Complete-DVR Ribet Extension Lemma (Semisimplification / Direct-Sum / Non-Split Form)**:
from a `G`-stable full lattice `Λ` whose mod-`𝔪` reduction has graded pieces `ρ₁` and `ρ₂`
(in either order, split, or non-split), produces a `G`-stable full lattice `Λ' ≤ Λ` realizing a
non-split `R[G]`-extension `0 → ρ₁ → Λ' ⧸ 𝔪Λ' → ρ₂ → 0`. -/
theorem exists_nonsplit_mod_maximalIdeal_extension_of_semisimplification
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV} {W₁ : Type u₁} {W₂ : Type u₂}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [AddCommGroup W₁] [Module R W₁] [Nontrivial W₁]
    [AddCommGroup W₂] [Module R W₂] [Nontrivial W₂]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (ρ₁ : Representation R G W₁) (ρ₂ : Representation R G W₂)
    (hss :
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv ρ₁) ∧
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv ρ₂)) ∨
      Nonempty ((latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
        (maximalIdeal_smul_stable ρ hΛ)).Equiv (ρ₁.prod ρ₂)) ∨
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv ρ₁) ∧
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv ρ₂))) :
    ∃ (Λ' B' : Submodule R V) (hΛ' : ∀ g : G, ∀ x ∈ Λ', ρ g x ∈ Λ')
      (hB' : ∀ g : G, ∀ x ∈ B', ρ g x ∈ B')
      (hB'_le : maximalIdeal R • Λ' ≤ B') (hB'_top : B' ≤ Λ'),
      Λ'.IsFullLattice K ∧ Λ' ≤ Λ ∧
      Nonempty ((latticeQuotientRep ρ hB'_le hB'
        (maximalIdeal_smul_stable ρ hΛ')).Equiv ρ₁) ∧
      Nonempty ((latticeQuotientRep ρ hB'_top hΛ' hB').Equiv ρ₂) ∧
      ¬ ∃ s : (latticeQuotientRep ρ hB'_top hΛ' hB').IntertwiningMap
          (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ') hΛ'
            (maximalIdeal_smul_stable ρ hΛ')),
        ∀ q, Submodule.factor (Submodule.comap_mono hB'_le) (s q) = q := by
  rcases hss with h1 | hne | ⟨A₁, hA₁, hlo, hup, ⟨e₁⟩, ⟨e₂⟩⟩
  · exact nonsplit_mod_maximalIdeal_of_graded ρ Λ hΛ ρ₁ ρ₂ h1
  · obtain ⟨e⟩ := hne
    exact nonsplit_mod_maximalIdeal_of_graded ρ Λ hΛ ρ₁ ρ₂
      (semisimple_sub_of_prod_equiv ρ Λ hΛ ρ₁ ρ₂ e)
  · by_cases hsplit : ∃ s : (latticeQuotientRep ρ hup hΛ hA₁).IntertwiningMap
        (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
          (maximalIdeal_smul_stable ρ hΛ)),
        ∀ q, Submodule.factor (Submodule.comap_mono hlo) (s q) = q
    · rcases hsplit with ⟨s, hs⟩
      exact nonsplit_mod_maximalIdeal_of_graded ρ Λ hΛ ρ₁ ρ₂ (semisimple_sub_of_prod_equiv ρ Λ hΛ
        ρ₁ ρ₂ (prod_equiv_of_quotient_splitting ρ Λ hΛ A₁ hA₁ hlo hup e₁ e₂ s hs).some)
    · exact ⟨Λ, A₁, hΛ, hA₁, hlo, hup, ‹_›, le_rfl, ⟨e₁⟩, ⟨e₂⟩, hsplit⟩

section ResLiftHelpers
variable (R : Type*) [CommRing R] [IsLocalRing R]
private noncomputable def resLift (a : ResidueField R) : R :=
  Classical.choose (residue_surjective (R := R) a)
variable {R}
private lemma smul_resLift_eq {M : Type*} [AddCommGroup M] [Module R M]
    (hM : ∀ r ∈ maximalIdeal R, ∀ x : M, r • x = 0) (r : R) (a : ResidueField R)
    (hra : residue R r = a) (x : M) : resLift R a • x = r • x := by
  have hsub : resLift R a - r ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_sub,
      show residue R (resLift R a) = a from Classical.choose_spec (residue_surjective a), hra,
      sub_self]
  simpa only [sub_smul, sub_eq_zero] using hM _ hsub x

private lemma maximalIdeal_smul_latticeQuotient_eq_zero {V : Type*} [AddCommGroup V] [Module R V]
    {Λ B : Submodule R V} (hB : maximalIdeal R • Λ ≤ B) (r : R) (hr : r ∈ maximalIdeal R)
    (x : ↥Λ ⧸ B.comap Λ.subtype) : r • x = 0 := by
  induction x using Submodule.Quotient.induction_on with | H y =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hB (Submodule.smul_mem_smul hr y.2)

@[instance_reducible]
private noncomputable def residueFieldModuleOfAnnihilated {Q : Type*} [AddCommGroup Q] [Module R Q]
    (hQ : ∀ r ∈ maximalIdeal R, ∀ x : Q, r • x = 0) : Module (ResidueField R) Q where
  smul a x := resLift R a • x
  one_smul x := by change resLift R 1 • x = x; rw [smul_resLift_eq hQ 1 1 (map_one _), one_smul]
  mul_smul a b x := by
    obtain ⟨r, rfl⟩ := residue_surjective (R := R) a
    obtain ⟨s, rfl⟩ := residue_surjective (R := R) b
    change resLift R _ • x = resLift R _ • (resLift R _ • x)
    rw [smul_resLift_eq hQ (r * s) _ (map_mul _ r s), smul_resLift_eq hQ s _ rfl,
      smul_resLift_eq hQ r _ rfl, mul_smul]
  smul_zero _ := smul_zero _; smul_add _ _ _ := smul_add _ _ _
  add_smul a b x := by
    obtain ⟨r, rfl⟩ := residue_surjective (R := R) a
    obtain ⟨s, rfl⟩ := residue_surjective (R := R) b
    change resLift R _ • x = resLift R _ • x + resLift R _ • x
    rw [smul_resLift_eq hQ (r + s) _ (map_add _ r s), smul_resLift_eq hQ r _ rfl,
      smul_resLift_eq hQ s _ rfl, add_smul]
  zero_smul x := by change resLift R 0 • x = 0; rw [smul_resLift_eq hQ 0 0 (map_zero _), zero_smul]

private lemma exists_residueField_section {Q₀ Q₂ : Type*} [AddCommGroup Q₀] [Module R Q₀]
    [AddCommGroup Q₂] [Module R Q₂] (hQ₀ : ∀ r ∈ maximalIdeal R, ∀ x : Q₀, r • x = 0)
    (hQ₂ : ∀ r ∈ maximalIdeal R, ∀ x : Q₂, r • x = 0) (p : Q₀ →ₗ[R] Q₂)
    (hp : Function.Surjective p) : ∃ σ : Q₂ →ₗ[R] Q₀, ∀ q, p (σ q) = q := by
  let _ := residueFieldModuleOfAnnihilated hQ₀; let _ := residueFieldModuleOfAnnihilated hQ₂
  let pk : Q₀ →ₗ[ResidueField R] Q₂ :=
    { toFun := p, map_add' := p.map_add, map_smul' a x := by
        obtain ⟨r, rfl⟩ := residue_surjective (R := R) a
        change p (resLift R (residue R r) • x) = resLift R (residue R r) • p x
        rw [smul_resLift_eq hQ₀ r _ rfl, smul_resLift_eq hQ₂ r _ rfl, p.map_smul] }
  obtain ⟨σk, hσk⟩ := LinearMap.exists_rightInverse_of_surjective pk (LinearMap.range_eq_top.mpr hp)
  exact ⟨
    { toFun := σk, map_add' := σk.map_add, map_smul' r q := by
        change σk (r • q) = r • σk q
        rw [← smul_resLift_eq hQ₂ r _ rfl, ← smul_resLift_eq hQ₀ r _ rfl]
        exact σk.map_smul (residue R r) q }, fun q ↦ congrArg (fun f ↦ f q) hσk⟩
end ResLiftHelpers

open scoped TensorProduct in
private noncomputable def adjEquivHom {S G n₁ n₂ : Type*} [CommRing S] [Group G] [Fintype n₁]
    [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] (ρ₁ : G →* Matrix.GeneralLinearGroup n₁ S)
    (ρ₂ : G →* Matrix.GeneralLinearGroup n₂ S) :
    BlockGMAAdjoint ρ₁ ρ₂ S ≃ₗ[S] ((n₂ → S) →ₗ[S] (n₁ → S)) :=
  (blockGMAAdjointEquivHomTensor S).trans
    (LinearEquiv.congrRight (M := n₂ → S) (TensorProduct.rid S (n₁ → S)))

open scoped TensorProduct in
private lemma adjEquivHom_smul_group {S G n₁ n₂ : Type*} [CommRing S] [Group G] [Fintype n₁]
    [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂] {ρ₁ : G →* Matrix.GeneralLinearGroup n₁ S}
    {ρ₂ : G →* Matrix.GeneralLinearGroup n₂ S} (g : G) (X : BlockGMAAdjoint ρ₁ ρ₂ S) (v : n₂ → S) :
    adjEquivHom ρ₁ ρ₂ (g • X) v =
      ofMatrixGL ρ₁ g (adjEquivHom ρ₁ ρ₂ X (ofMatrixGL ρ₂ g⁻¹ v)) := by
  change TensorProduct.rid S (n₁ → S) (blockGMAAdjointEquivHomTensor S (g • X) v) = _
  rw [blockGMAAdjointEquivHomTensor_smul_group]
  have hrid : ∀ z : (n₁ → S) ⊗[S] S, TensorProduct.rid S (n₁ → S) (((matrixRepTensor ρ₁).ρ g) z) =
      ofMatrixGL ρ₁ g (TensorProduct.rid S (n₁ → S) z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u s => rw [matrixRepTensor_ρ_apply, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
        map_smul, ofMatrixGL_apply_apply]
    | add x y hx hy =>
      refine (congrArg (TensorProduct.rid S (n₁ → S))
        (((matrixRepTensor (M := S) ρ₁).ρ g).map_add x y)).trans ?_
      refine ((TensorProduct.rid S (n₁ → S)).map_add _ _).trans ((congrArg₂ (· + ·) hx hy).trans ?_)
      exact ((ofMatrixGL ρ₁ g).map_add _ _).symm.trans
        (congrArg (ofMatrixGL ρ₁ g) ((TensorProduct.rid S (n₁ → S)).map_add x y).symm)
  exact hrid _

private lemma nonzero_firstCohomology_of_nonsplit_mod_maximalIdeal
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV} {d₁ : Type u₁} {d₂ : Type u₂}
    [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (ρ : Representation K G V) (Λ' B' : Submodule R V)
    (hΛ' : ∀ g : G, ∀ x ∈ Λ', ρ g x ∈ Λ') (hB' : ∀ g : G, ∀ x ∈ B', ρ g x ∈ B')
    (hB'_le : maximalIdeal R • Λ' ≤ B') (hB'_top : B' ≤ Λ')
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField R))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField R))
    (ψ₁ : (latticeQuotientRep ρ hB'_le hB' (maximalIdeal_smul_stable ρ hΛ')).Equiv
      ((ofMatrixGL ρ₁).restrictScalars R))
    (ψ₂ : (latticeQuotientRep ρ hB'_top hΛ' hB').Equiv
      ((ofMatrixGL ρ₂).restrictScalars R))
    (hns : ¬ ∃ s : (latticeQuotientRep ρ hB'_top hΛ' hB').IntertwiningMap
        (latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ') hΛ'
          (maximalIdeal_smul_stable ρ hΛ')),
      ∀ q, Submodule.factor (Submodule.comap_mono hB'_le) (s q) = q) :
    ∃ c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)),
      NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) c ≠ 0 ∧
      IsEmpty (extensionShortComplex c).Splitting := by
  let q₀ := latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ') hΛ'
    (maximalIdeal_smul_stable ρ hΛ')
  let q₁ := latticeQuotientRep ρ hB'_le hB' (maximalIdeal_smul_stable ρ hΛ')
  let q₂ := latticeQuotientRep ρ hB'_top hΛ' hB'
  let Q₀ := ↥Λ' ⧸ (maximalIdeal R • Λ').comap Λ'.subtype
  let Q₁ := ↥B' ⧸ (maximalIdeal R • Λ').comap B'.subtype; let Q₂ := ↥Λ' ⧸ B'.comap Λ'.subtype
  let p : Q₀ →ₗ[R] Q₂ := Submodule.factor (Submodule.comap_mono hB'_le)
  let i : Q₁ →ₗ[R] Q₀ := Submodule.mapQ _ _ (Submodule.inclusion hB'_top) fun _ hx ↦ hx
  obtain ⟨σ, hσ⟩ := exists_residueField_section (maximalIdeal_smul_latticeQuotient_eq_zero le_rfl)
    (maximalIdeal_smul_latticeQuotient_eq_zero hB'_le) p (Submodule.factor_surjective _)
  have hi_inj : Function.Injective i := (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
    induction u using Submodule.Quotient.induction_on with | H x =>
      change (Submodule.Quotient.mk ⟨x.1, hB'_top x.2⟩ : Q₀) = 0 at hu
      rw [Submodule.Quotient.mk_eq_zero] at hu ⊢; exact hu
  have hp_int : ∀ g (z : Q₀), p (q₀ g z) = q₂ g (p z) := fun _ ↦ Quotient.ind fun _ ↦ rfl
  have hi_int : ∀ g (u : Q₁), i (q₁ g u) = q₀ g (i u) := fun _ ↦ Quotient.ind fun _ ↦ rfl
  have hψ₂_int : ∀ g (q : Q₂), ψ₂ (q₂ g q) = ofMatrixGL ρ₂ g (ψ₂ q) := fun g q ↦ by
    have h := congrArg (fun φ ↦ φ q) (ψ₂.isIntertwining' g)
    change ψ₂ (q₂ g q) = ((ofMatrixGL ρ₂).restrictScalars R g) (ψ₂ q) at h
    rwa [Representation.restrictScalars_apply] at h
  have hδ_ex : ∀ (g : G) (v : d₂ → ResidueField R),
      ∃ u : Q₁, i u = q₀ g (σ (ψ₂.symm v)) - σ (ψ₂.symm (ofMatrixGL ρ₂ g v)) := by
    intro g v; obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _
      (q₀ g (σ (ψ₂.symm v)) - σ (ψ₂.symm (ofMatrixGL ρ₂ g v)))
    have hpz : p (Submodule.Quotient.mk x) = 0 := by
      have hψ : q₂ g (ψ₂.symm v) = ψ₂.symm (ofMatrixGL ρ₂ g v) := ψ₂.injective (by
        change ψ₂ (q₂ g (ψ₂.symm v)) = ψ₂ (ψ₂.symm (ofMatrixGL ρ₂ g v))
        rw [hψ₂_int, ψ₂.apply_symm_apply, ψ₂.apply_symm_apply])
      rw [hx, map_sub, hp_int, hσ, hσ, hψ, sub_self]
    exact ⟨Submodule.Quotient.mk ⟨x.1,
      (Submodule.Quotient.mk_eq_zero (B'.comap Λ'.subtype)).mp hpz⟩,
      hx⟩
  let u₀ : G → (d₂ → ResidueField R) → Q₁ := fun g v ↦ Classical.choose (hδ_ex g v)
  have hu₀ : ∀ g v, i (u₀ g v) = q₀ g (σ (ψ₂.symm v)) - σ (ψ₂.symm (ofMatrixGL ρ₂ g v)) :=
    fun g v ↦ Classical.choose_spec (hδ_ex g v)
  let δ : G → (d₂ → ResidueField R) →ₗ[ResidueField R] (d₁ → ResidueField R) := fun g ↦
    { toFun v := ψ₁ (u₀ g v)
      map_add' _ _ := by
        rw [← map_add]; congr 1; exact hi_inj (by simp only [map_add, hu₀, sub_eq_add_neg]; abel)
      map_smul' a v := by
        obtain ⟨r, rfl⟩ := residue_surjective (R := R) a
        have hsm1 : residue R r • v = r • v := by rw [← algebraMap_smul (ResidueField R) r v]; rfl
        have hsm2 : residue R r • ψ₁ (u₀ g v) = r • ψ₁ (u₀ g v) := by
          rw [← algebraMap_smul (ResidueField R) r _]; rfl
        change ψ₁ (u₀ g (residue R r • v)) = residue R r • ψ₁ (u₀ g v)
        rw [hsm1, hsm2, ← map_smul ψ₁]; congr 1; apply hi_inj
        have hmr : ofMatrixGL ρ₂ g (r • v) = r • ofMatrixGL ρ₂ g v := by
          rw [← hsm1, map_smul, ← algebraMap_smul (ResidueField R) r _]; rfl
        rw [map_smul, hu₀, hu₀, hmr, map_smul ψ₂.symm, σ.map_smul, (q₀ g).map_smul,
          map_smul ψ₂.symm, σ.map_smul, smul_sub] }
  let cFun : G → BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R) := fun g ↦
    (adjEquivHom ρ₁ ρ₂).symm (δ g ∘ₗ ofMatrixGL ρ₂ g⁻¹)
  have hact_inv : ∀ g w, ofMatrixGL ρ₂ g (ofMatrixGL ρ₂ g⁻¹ w) = w :=
    fun g w ↦ by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hcoc : NumberTheory.IsOneCocycle G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) cFun := by
    intro g h; apply (adjEquivHom ρ₁ ρ₂).injective; apply LinearMap.ext; intro v
    have hinv : ofMatrixGL ρ₂ (g * h)⁻¹ v =
        ofMatrixGL ρ₂ h⁻¹ (ofMatrixGL ρ₂ g⁻¹ v) := by
      rw [_root_.mul_inv_rev, map_mul]; rfl
    rw [map_add, LinearMap.add_apply, adjEquivHom_smul_group]
    simp only [cFun, LinearEquiv.apply_symm_apply, LinearMap.comp_apply, hinv]
    let w := ofMatrixGL ρ₂ h⁻¹ (ofMatrixGL ρ₂ g⁻¹ v)
    have hψ₁ : ofMatrixGL ρ₁ g (ψ₁ (u₀ h w)) = ψ₁ (q₁ g (u₀ h w)) := by
      have hint := congrArg (fun φ ↦ φ (u₀ h w)) (ψ₁.isIntertwining' g)
      change ψ₁ (q₁ g (u₀ h w)) = ((ofMatrixGL ρ₁).restrictScalars R g) (ψ₁ _) at hint
      rw [Representation.restrictScalars_apply] at hint; exact hint.symm
    change ψ₁ (u₀ (g * h) w) =
      ψ₁ (u₀ g (ofMatrixGL ρ₂ g⁻¹ v)) + ofMatrixGL ρ₁ g (ψ₁ (u₀ h w))
    rw [hψ₁, ← map_add]; congr 1; apply hi_inj
    rw [map_add, hi_int, hu₀ (g * h) w, hu₀ g, hu₀ h w, map_sub,
      hact_inv h (ofMatrixGL ρ₂ g⁻¹ v), show ofMatrixGL ρ₂ (g * h) w = v by
        rw [map_mul, mul_apply_eq_comp, hact_inv h _, hact_inv g v],
      map_mul, hact_inv g v, mul_apply_eq_comp]; abel
  let c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) :=
    ⟨cFun, NumberTheory.mem_oneCocycleAddSubgroup_iff.mpr hcoc⟩
  have hc_ne : NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) c ≠ 0 := by
    intro h0; rw [NumberTheory.firstCohomologyMk_eq_zero_iff_exists] at h0; rcases h0 with ⟨X, hX⟩
    let F := adjEquivHom ρ₁ ρ₂ (-X)
    have hF : ∀ g v, F (ofMatrixGL ρ₂ g v) = ofMatrixGL ρ₁ g (F v) + δ g v :=
      fun g v ↦ by
        have hXg := congrArg (fun Z ↦ adjEquivHom ρ₁ ρ₂ Z (ofMatrixGL ρ₂ g v)) (hX g)
        rw [map_sub, LinearMap.sub_apply, adjEquivHom_smul_group] at hXg
        have hcancel : ofMatrixGL ρ₂ g⁻¹ (ofMatrixGL ρ₂ g v) = v := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        have hc_eq : adjEquivHom ρ₁ ρ₂ (c.1 g) (ofMatrixGL ρ₂ g v) = δ g v := by
          change adjEquivHom ρ₁ ρ₂ (cFun g) (ofMatrixGL ρ₂ g v) = _; simp [cFun]
        rw [hcancel, hc_eq] at hXg
        have hF_eq : ∀ w, F w = -adjEquivHom ρ₁ ρ₂ X w := fun w ↦ by simp [F]
        rw [hF_eq, hF_eq, hXg, map_neg]; abel
    let sLin : Q₂ →ₗ[R] Q₀ :=
      { toFun q := i (ψ₁.symm (F (ψ₂ q))) + σ q, map_add' _ _ := by simp [map_add]; abel
        map_smul' r x := by
          have hr : F (r • ψ₂ x) = r • F (ψ₂ x) := by
            rw [← algebraMap_smul (ResidueField R) r, ← algebraMap_smul (ResidueField R) r (F _)]
            exact F.map_smul _ _
          simp [map_smul, hr, smul_add] }
    apply hns; refine ⟨{ toLinearMap := sLin, isIntertwining' := fun g ↦ ?_ }, fun q ↦ ?_⟩
    · apply LinearMap.ext; intro q
      change i (ψ₁.symm (F (ψ₂ (q₂ g q)))) + σ (q₂ g q) = q₀ g (i (ψ₁.symm (F (ψ₂ q))) + σ q)
      have hψ₁ : ∀ z, ψ₁.symm (ofMatrixGL ρ₁ g z) = q₁ g (ψ₁.symm z) := fun z ↦
        ψ₁.injective (by
          change ψ₁ (ψ₁.symm (ofMatrixGL ρ₁ g z)) = ψ₁ (q₁ g (ψ₁.symm z))
          rw [ψ₁.apply_symm_apply]
          have h := congrArg (fun φ ↦ φ (ψ₁.symm z)) (ψ₁.isIntertwining' g)
          change ψ₁ (q₁ g (ψ₁.symm z)) =
            ((ofMatrixGL ρ₁).restrictScalars R g) (ψ₁ (ψ₁.symm z)) at h
          rw [Representation.restrictScalars_apply, ψ₁.apply_symm_apply] at h; exact h.symm)
      have hσ_eq : q₀ g (σ q) = σ (q₂ g q) + i (u₀ g (ψ₂ q)) := by
        have hu := hu₀ g (ψ₂ q); rw [ψ₂.symm_apply_apply, ← hψ₂_int, ψ₂.symm_apply_apply] at hu
        exact eq_add_of_sub_eq' hu.symm
      rw [map_add, hσ_eq, ← hi_int, hψ₂_int, hF g (ψ₂ q), map_add, map_add, hψ₁,
        show δ g (ψ₂ q) = ψ₁ (u₀ g (ψ₂ q)) from rfl, ψ₁.symm_apply_apply]; abel
    · change p (i (ψ₁.symm (F (ψ₂ q))) + σ q) = q
      have hpi : ∀ u : Q₁, p (i u) = 0 := Quotient.ind fun x ↦
        (Submodule.Quotient.mk_eq_zero _).mpr x.2
      rw [map_add, hpi _, zero_add, hσ]
  exact ⟨c, hc_ne, ⟨fun sp ↦ hc_ne ((nonempty_splitting_extensionShortComplex_iff_eq_zero c).mp
    ⟨sp⟩)⟩⟩

/-- **Nonzero `H¹` Class of Ribet's Extension**: realizes Ribet's non-split lattice `Λ'` as a
nonzero cohomology class in `H¹(G, BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R))` with non-split
`extensionShortComplex`. -/
theorem exists_nonzero_firstCohomology_of_isIrreducible_lattice
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV} {d₁ : Type u₁} {d₂ : Type u₂}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
    (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ)
    (hne_top : A₁ ≠ Λ) (hne_bot : A₁ ≠ maximalIdeal R • Λ)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField R))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField R))
    (h₁ : Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
      ((ofMatrixGL ρ₁).restrictScalars R)))
    (h₂ : Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
      ((ofMatrixGL ρ₂).restrictScalars R))) :
    ∃ c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)),
      NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) c ≠ 0 ∧
      IsEmpty (extensionShortComplex c).Splitting := by
  obtain ⟨Λ', B', hΛ', hB', hB'_le, hB'_top, _, _, ⟨f₁⟩, ⟨f₂⟩, hns⟩ :=
    exists_nonsplit_mod_maximalIdeal_extension_of_isIrreducible ρ Λ hΛ A₁ hA₁ hlo hup
      hne_top hne_bot
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
  exact nonzero_firstCohomology_of_nonsplit_mod_maximalIdeal ρ Λ' B' hΛ' hB' hB'_le hB'_top
    ρ₁ ρ₂ (f₁.trans e₁) (f₂.trans e₂) hns

/-- **Nonzero `H¹` Class of Ribet's Extension (Semisimplification Form)**: produces a nonzero class
in `H¹(G, BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R))` whose `extensionShortComplex` does not split. -/
theorem exists_nonzero_firstCohomology_of_semisimplification
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV} {d₁ : Type u₁} {d₂ : Type u₂}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] [Nonempty d₁] [Nonempty d₂]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField R))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField R))
    (hss :
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      Nonempty ((latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
        (maximalIdeal_smul_stable ρ hΛ)).Equiv
        (((ofMatrixGL ρ₁).restrictScalars R).prod
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R)))) :
    ∃ c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)),
      NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) c ≠ 0 ∧
      IsEmpty (extensionShortComplex c).Splitting := by
  obtain ⟨Λ', B', hΛ', hB', hB'_le, hB'_top, _, _, ⟨f₁⟩, ⟨f₂⟩, hns⟩ :=
    exists_nonsplit_mod_maximalIdeal_extension_of_semisimplification ρ Λ hΛ
      ((ofMatrixGL ρ₁).restrictScalars R)
      ((ofMatrixGL ρ₂).restrictScalars R) hss
  exact nonzero_firstCohomology_of_nonsplit_mod_maximalIdeal ρ Λ' B' hΛ' hB' hB'_le hB'_top
    ρ₁ ρ₂ f₁ f₂ hns

/-- **Nonzero `R`-Linear Homomorphism into `H¹` (Semisimplification Form)**: induces a nonzero,
injective `R`-linear homomorphism `(R ⧸ maximalIdeal R) →ₗ[R] H¹`. -/
theorem exists_nonzero_hom_firstCohomology_of_semisimplification
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV} {d₁ : Type u₁} {d₂ : Type u₂}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] [Nonempty d₁] [Nonempty d₂]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField R))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField R))
    (hss :
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      Nonempty ((latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
        (maximalIdeal_smul_stable ρ hΛ)).Equiv
        (((ofMatrixGL ρ₁).restrictScalars R).prod
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R)))) :
    ∃ f : (R ⧸ maximalIdeal R) →ₗ[R]
        NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)),
      f ≠ 0 ∧ Function.Injective f := by
  obtain ⟨c, hc_ne, _⟩ := exists_nonzero_firstCohomology_of_semisimplification ρ Λ hΛ ρ₁ ρ₂ hss
  let H := NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R))
  let ξ : H := NumberTheory.firstCohomologyMk G _ c
  let g : R →ₗ[R] H :=
    { toFun r := r • ξ, map_add' r s := add_smul r s ξ, map_smul' r s := mul_smul r s ξ }
  have hker : maximalIdeal R ≤ LinearMap.ker g := fun r hr ↦ by
    rw [LinearMap.mem_ker]; change r • NumberTheory.firstCohomologyMk G _ c = 0
    rw [NumberTheory.smul_firstCohomologyMk]
    have hc0 : (⟨r • (c : G → _), c.2.smul r⟩ :
        NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R))) = 0 := by
      apply Subtype.ext; funext x; apply BlockGMAAdjoint.ext; ext p q
      change r • (c.1 x).toMatrix p q = 0
      rw [← algebraMap_smul (ResidueField R) r, ResidueField.algebraMap_eq,
        (residue_eq_zero_iff r).mpr hr, zero_smul]
    rw [hc0, map_zero]
  refine ⟨Submodule.liftQ (maximalIdeal R) g hker, fun hf0 ↦ hc_ne ?_, ?_⟩
  · have h1 := congrArg (fun φ : (R ⧸ maximalIdeal R) →ₗ[R] H ↦
      φ (Submodule.Quotient.mk 1)) hf0
    change (1 : R) • ξ = 0 at h1; rwa [one_smul] at h1
  · rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change r • ξ = 0 at hq; rw [Submodule.Quotient.mk_eq_zero]
    by_contra hr; obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hr
    exact hc_ne (by
      calc ξ = ((u⁻¹ : Rˣ) : R) • (((u : Rˣ) : R) • ξ) := by
            rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        _ = 0 := by rw [hq, smul_zero])

/-- **Nonzero `Ext¹` Class of Ribet's Extension**: in the lattice setting, whenever
`Rep (ResidueField R) G` carries `Ext`, `extensionShortComplex c` has a nonzero `Ext¹` class. -/
theorem exists_nonzero_extClass_of_isIrreducible_lattice
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV} {d₁ : Type u₁} {d₂ : Type u₂}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
    (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ)
    (hne_top : A₁ ≠ Λ) (hne_bot : A₁ ≠ maximalIdeal R • Λ)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField R))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField R))
    (h₁ : Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
      ((ofMatrixGL ρ₁).restrictScalars R)))
    (h₂ : Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
      ((ofMatrixGL ρ₂).restrictScalars R)))
    [CategoryTheory.HasExt.{wExt} (Rep.{max uR u₁ u₂ uR} (ResidueField R) G)] :
    ∃ c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)),
      NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) c ≠ 0 ∧
      (extensionShortComplex_shortExact c).extClass ≠ 0 ∧
      IsEmpty (extensionShortComplex c).Splitting := by
  obtain ⟨c, hc_ne, hns⟩ := exists_nonzero_firstCohomology_of_isIrreducible_lattice ρ Λ hΛ A₁ hA₁
    hlo hup hne_top hne_bot ρ₁ ρ₂ h₁ h₂
  exact ⟨c, hc_ne, (extClass_extensionShortComplex_eq_zero_iff c).not.mpr hc_ne, hns⟩

/-- **Nonzero `Ext¹` Class of Ribet's Extension (Semisimplification Form)**: whenever
`Rep (ResidueField R) G` carries `Ext`, `extensionShortComplex c` has a nonzero `Ext¹` class. -/
theorem exists_nonzero_extClass_of_semisimplification
    {R : Type uR} {K : Type uK} {G : Type uG} {V : Type uV} {d₁ : Type u₁} {d₂ : Type u₂}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] [Nonempty d₁] [Nonempty d₂]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField R))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField R))
    (hss :
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      Nonempty ((latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
        (maximalIdeal_smul_stable ρ hΛ)).Equiv
        (((ofMatrixGL ρ₁).restrictScalars R).prod
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R))))
    [CategoryTheory.HasExt.{wExt} (Rep.{max uR u₁ u₂ uR} (ResidueField R) G)] :
    ∃ c : NumberTheory.oneCocycleAddSubgroup G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)),
      NumberTheory.firstCohomologyMk G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField R)) c ≠ 0 ∧
      (extensionShortComplex_shortExact c).extClass ≠ 0 ∧
      IsEmpty (extensionShortComplex c).Splitting := by
  obtain ⟨c, hc_ne, hns⟩ := exists_nonzero_firstCohomology_of_semisimplification ρ Λ hΛ ρ₁ ρ₂ hss
  exact ⟨c, hc_ne, (extClass_extensionShortComplex_eq_zero_iff c).not.mpr hc_ne, hns⟩

end RibetLemma

section PadicLatticeWitness
open scoped MonoidAlgebra

private def s3Lift {R : Type*} [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 3 → R) where
  toFun v := ![v 0, v 1, -(v 0 + v 1)]
  map_add' _ _ := by ext k; fin_cases k <;> simp; ring
  map_smul' _ _ := by ext k; fin_cases k <;> simp; ring

private lemma s3Lift_perm {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3)) (v : Fin 2 → R) :
    s3Lift (fun i : Fin 2 ↦ s3Lift v (σ⁻¹ i.castSucc)) = fun j : Fin 3 ↦ s3Lift v (σ⁻¹ j) := by
  ext j; fin_cases j <;> try rfl
  have hs : ∑ k : Fin 3, s3Lift v (σ⁻¹ k) = 0 :=
    (Equiv.sum_comp σ⁻¹ (s3Lift v)).trans (by rw [Fin.sum_univ_three]; simp [s3Lift])
  rw [Fin.sum_univ_three] at hs
  change -(s3Lift v (σ⁻¹ 0) + s3Lift v (σ⁻¹ 1)) = s3Lift v (σ⁻¹ 2)
  exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_assoc] using hs)

private noncomputable def s3PadicRep :
    Representation ℚ_[3] (Equiv.Perm (Fin 3)) (Fin 2 → ℚ_[3]) where
  toFun σ :=
    { toFun v i := s3Lift v (σ⁻¹ i.castSucc), map_add' _ _ := funext fun _ ↦ by simp
      map_smul' _ _ := funext fun _ ↦ by simp }
  map_one' := LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
  map_mul' σ τ := LinearMap.ext fun v ↦ funext fun i ↦ by
    change s3Lift v ((σ * τ)⁻¹ i.castSucc) =
      s3Lift (fun k : Fin 2 ↦ s3Lift v (τ⁻¹ k.castSucc)) (σ⁻¹ i.castSucc)
    rw [s3Lift_perm]; rfl

private lemma s3PadicRep_isIrreducible : Representation.IsIrreducible s3PadicRep := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let e := s3PadicRep.asModuleEquiv
  have hsub_nt : Nontrivial (Submodule ℚ_[3][Equiv.Perm (Fin 3)] s3PadicRep.asModule) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have hm : (e.symm (Pi.single 0 (1 : ℚ_[3])) : s3PadicRep.asModule) ∈
          (⊥ : Submodule ℚ_[3][Equiv.Perm (Fin 3)] s3PadicRep.asModule) := h ▸ Submodule.mem_top
      have := congrArg (fun x ↦ e x 0) ((Submodule.mem_bot ℚ_[3][Equiv.Perm (Fin 3)]).mp hm)
      simp at this⟩⟩
  refine @IsSimpleModule.mk _ _ _ _ _ (@IsSimpleOrder.mk _ _ _ hsub_nt fun W ↦ ?_)
  by_cases hbot : W = ⊥; · exact Or.inl hbot
  refine Or.inr (eq_top_iff.mpr fun z _ ↦ ?_)
  obtain ⟨w₀, hw₀W, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hW : ∀ σ (c : ℚ_[3]) v, e.symm v ∈ W → e.symm (c • s3PadicRep σ v) ∈ W := by
    intro σ c v hv
    rw [show e.symm (c • s3PadicRep σ v) = MonoidAlgebra.single σ c • e.symm v from
      e.symm_apply_eq.mpr (by
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
          LinearMap.smul_apply, e.apply_symm_apply])]
    exact W.smul_mem _ hv
  have hact : ∀ σ v, e.symm v ∈ W → e.symm (s3PadicRep σ v) ∈ W :=
    fun σ v hv ↦ by simpa using hW σ 1 v hv
  have hsm : ∀ (c : ℚ_[3]) v, e.symm v ∈ W → e.symm (c • v) ∈ W :=
    fun c v hv ↦ by simpa [s3PadicRep.map_one] using hW 1 c v hv
  let v₀ := e w₀; have hv₀W : e.symm v₀ ∈ W := by simpa [v₀] using hw₀W
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hw₀ne (e.injective (by simpa [v₀] using h0))
  have hsw : ∀ a b : Fin 2, a ≠ b → e.symm (Pi.single a (1 : ℚ_[3])) ∈ W →
      e.symm (Pi.single b (1 : ℚ_[3])) ∈ W := fun a b hab ha ↦
    (by fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
        all_goals ext i; fin_cases i <;> simp [s3PadicRep, s3Lift, Equiv.swap_apply_def] :
      s3PadicRep (Equiv.swap 0 1) (Pi.single a (1 : ℚ_[3])) = Pi.single b 1) ▸ hact _ _ ha
  have he01 : e.symm (Pi.single 0 (1 : ℚ_[3])) ∈ W ∧ e.symm (Pi.single 1 (1 : ℚ_[3])) ∈ W := by
    by_cases h20 : 2 * v₀ 0 + v₀ 1 = 0
    · have h12 : v₀ 0 + 2 * v₀ 1 ≠ 0 := fun h12 ↦ by
        have hv0 : v₀ 0 = 0 := by linear_combination (2 * h20 - h12) / 3
        have hv1 : v₀ 1 = 0 := by linear_combination (2 * h12 - h20) / 3
        exact hv₀_ne (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])
      have he1 : e.symm (Pi.single 1 (1 : ℚ_[3])) ∈ W := (by
        ext i; fin_cases i <;> simp [s3PadicRep, s3Lift, Equiv.swap_apply_def]; field_simp [h12]
        ring : (v₀ 0 + 2 * v₀ 1)⁻¹ • (v₀ - s3PadicRep (Equiv.swap 1 2) v₀) = Pi.single 1 1) ▸
        hsm _ _ ((map_sub e.symm _ _).symm ▸ W.sub_mem hv₀W (hact _ v₀ hv₀W))
      exact ⟨hsw 1 0 (by decide) he1, he1⟩
    · have he0 : e.symm (Pi.single 0 (1 : ℚ_[3])) ∈ W := (by
        ext i; fin_cases i <;> simp [s3PadicRep, s3Lift, Equiv.swap_apply_def]; field_simp [h20]
        ring : (2 * v₀ 0 + v₀ 1)⁻¹ • (v₀ - s3PadicRep (Equiv.swap 0 2) v₀) = Pi.single 0 1) ▸
        hsm _ _ ((map_sub e.symm _ _).symm ▸ W.sub_mem hv₀W (hact _ v₀ hv₀W))
      exact ⟨he0, hsw 0 1 (by decide) he0⟩
  rw [show z = e.symm (e z 0 • Pi.single 0 1 + e z 1 • Pi.single 1 1) from
    e.injective (by ext i; fin_cases i <;> simp), map_add]
  exact W.add_mem (hsm _ _ he01.1) (hsm _ _ he01.2)

private noncomputable def s3PadicEmb : (Fin 2 → ℤ_[3]) →ₗ[ℤ_[3]] (Fin 2 → ℚ_[3]) where
  toFun x i := (x i : ℚ_[3])
  map_add' _ _ := funext fun _ ↦ map_add (algebraMap ℤ_[3] ℚ_[3]) _ _
  map_smul' _ _ := funext fun _ ↦ by simp [Algebra.smul_def]

private lemma s3PadicEmb_injective : Function.Injective s3PadicEmb := fun _ _ h ↦
  funext fun i ↦ PadicInt.coe_inj.mp (congrFun h i)

private noncomputable def s3PadicM1 : Submodule ℤ_[3] (Fin 2 → ℤ_[3]) :=
  Submodule.comap (LinearMap.proj (R := ℤ_[3]) (φ := fun _ : Fin 2 ↦ ℤ_[3]) 0 -
    LinearMap.proj (R := ℤ_[3]) (φ := fun _ : Fin 2 ↦ ℤ_[3]) 1) (maximalIdeal ℤ_[3])

private lemma s3PadicAct_eq (σ : Equiv.Perm (Fin 3)) (x : Fin 2 → ℤ_[3]) :
    s3PadicRep σ (s3PadicEmb x) = s3PadicEmb (fun i : Fin 2 ↦ s3Lift x (σ⁻¹ i.castSucc)) :=
  funext fun i ↦ (fun k : Fin 3 ↦ by fin_cases k <;> simp [s3Lift, s3PadicEmb] :
    ∀ k : Fin 3, ((s3Lift x k : ℤ_[3]) : ℚ_[3]) = s3Lift (s3PadicEmb x) k)
    (σ⁻¹ i.castSucc) |>.symm

private lemma s3PadicLattice_full : (Submodule.map s3PadicEmb ⊤).IsFullLattice ℚ_[3] :=
  { toIsLattice :=
      Submodule.IsLattice.of_fg ℚ_[3] (Submodule.FG.map s3PadicEmb Module.Finite.fg_top)
    span_eq_top := eq_top_iff.mpr fun v _ ↦ (show v = v 0 • s3PadicEmb (Pi.single 0 1) +
      v 1 • s3PadicEmb (Pi.single 1 1) from by ext i; fin_cases i <;> simp [s3PadicEmb]) ▸
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.mem_top, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.mem_top, rfl⟩)) }

private lemma s3PadicLattice_stable (σ : Equiv.Perm (Fin 3))
    (x : Fin 2 → ℚ_[3]) (hx : x ∈ Submodule.map s3PadicEmb ⊤) :
    s3PadicRep σ x ∈ Submodule.map s3PadicEmb ⊤ := by
  rcases hx with ⟨u, _, rfl⟩; exact ⟨_, Submodule.mem_top, (s3PadicAct_eq σ u).symm⟩

private lemma s3Padic_lift_sub_mem {u : Fin 2 → ℤ_[3]} (hu : u 0 - u 1 ∈ maximalIdeal ℤ_[3])
    (k : Fin 3) : s3Lift u k - u 0 ∈ maximalIdeal ℤ_[3] := by
  have h3 : ((3 : ℕ) : ℤ_[3]) ∈ maximalIdeal ℤ_[3] :=
    PadicInt.maximalIdeal_eq_span_p (p := 3) ▸ Ideal.subset_span rfl
  fin_cases k
  · dsimp [s3Lift]; rw [sub_self]; exact (maximalIdeal ℤ_[3]).zero_mem
  · dsimp [s3Lift]; rw [show u 1 - u 0 = -(u 0 - u 1) by ring]
    exact (maximalIdeal ℤ_[3]).neg_mem hu
  · dsimp [s3Lift]; rw [show -(u 0 + u 1) - u 0 = (u 0 - u 1) - 3 * u 0 by ring]
    exact (maximalIdeal ℤ_[3]).sub_mem hu ((maximalIdeal ℤ_[3]).mul_mem_right _ h3)

private lemma s3PadicSub_stable (σ : Equiv.Perm (Fin 3))
    (x : Fin 2 → ℚ_[3]) (hx : x ∈ s3PadicM1.map s3PadicEmb) :
    s3PadicRep σ x ∈ s3PadicM1.map s3PadicEmb := by
  rcases hx with ⟨u, hu, rfl⟩; refine ⟨_, ?_, (s3PadicAct_eq σ u).symm⟩
  change s3Lift u (σ⁻¹ 0) - s3Lift u (σ⁻¹ 1) ∈ maximalIdeal ℤ_[3]
  rw [show s3Lift u (σ⁻¹ 0) - s3Lift u (σ⁻¹ 1) =
    (s3Lift u (σ⁻¹ 0) - u 0) - (s3Lift u (σ⁻¹ 1) - u 0) by ring]
  exact (maximalIdeal ℤ_[3]).sub_mem (s3Padic_lift_sub_mem hu _) (s3Padic_lift_sub_mem hu _)

private lemma s3Padic_smul_le :
    maximalIdeal ℤ_[3] • Submodule.map s3PadicEmb ⊤ ≤ s3PadicM1.map s3PadicEmb :=
  Submodule.smul_le.mpr (by
    rintro r hr _ ⟨x, _, rfl⟩; refine ⟨r • x, ?_, map_smul s3PadicEmb r x⟩
    change (r • x) 0 - (r • x) 1 ∈ maximalIdeal ℤ_[3]
    rw [show (r • x) 0 - (r • x) 1 = r * (x 0 - x 1) by simp; ring]
    exact (maximalIdeal ℤ_[3]).mul_mem_right _ hr)

private lemma s3Padic_smul_fst_mem {y : Fin 2 → ℚ_[3]}
    (hy : y ∈ maximalIdeal ℤ_[3] • Submodule.map s3PadicEmb ⊤) :
    ∃ a ∈ maximalIdeal ℤ_[3], y 0 = (a : ℚ_[3]) :=
  Submodule.smul_induction_on hy
    (by rintro r hr _ ⟨x, _, rfl⟩
        exact ⟨r * x 0, Ideal.mul_mem_right _ _ hr, by simp [s3PadicEmb, Algebra.smul_def]⟩)
    (fun _ _ ⟨a, ha, hya⟩ ⟨b, hb, hyb⟩ ↦
      ⟨a + b, (maximalIdeal ℤ_[3]).add_mem ha hb, by simp [hya, hyb]⟩)

/-- **Concrete Unconditional `3`-Adic Non-Vacuity Witness for Ribet's Lemma**. -/
theorem ribet_padic_lattice_witness :
    ∃ (G : Type) (_ : Group G) (ρ : Representation ℚ_[3] G (Fin 2 → ℚ_[3])),
      Representation.IsIrreducible ρ ∧
      ∃ (Λ : Submodule ℤ_[3] (Fin 2 → ℚ_[3])) (_ : Λ.IsFullLattice ℚ_[3])
        (_ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
        (A₁ : Submodule ℤ_[3] (Fin 2 → ℚ_[3])) (_ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (_ : maximalIdeal ℤ_[3] • Λ ≤ A₁) (_ : A₁ ≤ Λ),
        A₁ ≠ Λ ∧ A₁ ≠ maximalIdeal ℤ_[3] • Λ := by
  let Λ := Submodule.map s3PadicEmb ⊤; let A₁ := s3PadicM1.map s3PadicEmb
  have hne_top : A₁ ≠ Λ := fun h ↦ by
    obtain ⟨x, hx, heq⟩ := (h ▸ (⟨Pi.single 0 1, Submodule.mem_top, rfl⟩ :
      s3PadicEmb (Pi.single 0 1) ∈ Λ) : s3PadicEmb (Pi.single 0 1) ∈ A₁)
    have hx0 : x 0 = 1 := PadicInt.coe_inj.mp (by simpa [s3PadicEmb] using congrFun heq 0)
    have hx1 : x 1 = 0 := PadicInt.coe_inj.mp (by simpa [s3PadicEmb] using congrFun heq 1)
    have hx' : x 0 - x 1 ∈ maximalIdeal ℤ_[3] := hx
    rw [hx0, hx1, sub_zero] at hx'
    exact (maximalIdeal.isMaximal ℤ_[3]).ne_top ((Ideal.eq_top_iff_one _).mpr hx')
  have hne_bot : A₁ ≠ maximalIdeal ℤ_[3] • Λ := fun h ↦ by
    have h1A₁ : s3PadicEmb (fun _ ↦ 1) ∈ A₁ := ⟨fun _ ↦ 1, by
      change (1 : ℤ_[3]) - 1 ∈ maximalIdeal ℤ_[3]; rw [sub_self]
      exact (maximalIdeal ℤ_[3]).zero_mem, rfl⟩
    obtain ⟨a, ha, ha1⟩ := s3Padic_smul_fst_mem (h ▸ h1A₁)
    have ha1' : ((1 : ℤ_[3]) : ℚ_[3]) = (a : ℚ_[3]) := by simpa [s3PadicEmb] using ha1
    exact (maximalIdeal.isMaximal ℤ_[3]).ne_top
      ((Ideal.eq_top_iff_one _).mpr (PadicInt.coe_inj.mp ha1' ▸ ha))
  exact ⟨Equiv.Perm (Fin 3), inferInstance, s3PadicRep, s3PadicRep_isIrreducible,
    Λ, s3PadicLattice_full, s3PadicLattice_stable, A₁, s3PadicSub_stable,
    s3Padic_smul_le, Submodule.map_mono le_top, hne_top, hne_bot⟩

/-- **Concrete Unconditional `3`-Adic Semisimplification Witness**: `s3PadicRep` on the full
`ℤ_[3]`-lattice has residual graded pieces `sign` and `1` over `ResidueField ℤ_[3]`,
unconditionally instantiating `exists_nonzero_hom_firstCohomology_of_semisimplification`. -/
theorem ribet_padic_semisimplification_witness :
    ∃ (G : Type) (_ : Group G) (ρ : Representation ℚ_[3] G (Fin 2 → ℚ_[3])),
      Representation.IsIrreducible ρ ∧
      ∃ (Λ : Submodule ℤ_[3] (Fin 2 → ℚ_[3])) (_ : Λ.IsFullLattice ℚ_[3])
        (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) (ResidueField ℤ_[3])),
        (∃ (A₁ : Submodule ℤ_[3] (Fin 2 → ℚ_[3])) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
          (hlo : maximalIdeal ℤ_[3] • Λ ≤ A₁) (hup : A₁ ≤ Λ),
          Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
            ((ofMatrixGL ρ₁).restrictScalars ℤ_[3])) ∧
          Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
            ((ofMatrixGL ρ₂).restrictScalars ℤ_[3]))) ∧
        ∃ f : (ℤ_[3] ⧸ maximalIdeal ℤ_[3]) →ₗ[ℤ_[3]]
            NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ (ResidueField ℤ_[3])),
          f ≠ 0 ∧ Function.Injective f := by
  let hup : s3PadicM1.map s3PadicEmb ≤ Submodule.map s3PadicEmb ⊤ := Submodule.map_mono le_top
  let ρ₁ : Equiv.Perm (Fin 3) →* Matrix.GeneralLinearGroup (Fin 1) (ResidueField ℤ_[3]) :=
    (Units.map (Matrix.scalar (Fin 1)).toMonoidHom).comp
      ((Units.map (Int.castRingHom (ResidueField ℤ_[3])).toMonoidHom).comp Equiv.Perm.sign)
  let ρ₂ : Equiv.Perm (Fin 3) →* Matrix.GeneralLinearGroup (Fin 1) (ResidueField ℤ_[3]) := 1
  have h3res : residue ℤ_[3] (3 : ℤ_[3]) = 0 := (residue_eq_zero_iff (3 : ℤ_[3])).mpr
    (PadicInt.maximalIdeal_eq_span_p (p := 3) ▸ Ideal.subset_span rfl)
  have eq_res : ∀ {a b : ℤ_[3]}, (∃ c, a - b = 3 * c) → residue ℤ_[3] a = residue ℤ_[3] b :=
    fun ⟨c, hc⟩ ↦ sub_eq_zero.mp (by rw [← map_sub, hc, map_mul, h3res, zero_mul])
  have hperm : ∀ σ : Equiv.Perm (Fin 3),
      ((σ⁻¹ 0 = 0 ∧ σ⁻¹ 1 = 1 ∨ σ⁻¹ 0 = 1 ∧ σ⁻¹ 1 = 2 ∨ σ⁻¹ 0 = 2 ∧ σ⁻¹ 1 = 0) ∧
        Equiv.Perm.sign σ = 1) ∨ ((σ⁻¹ 0 = 1 ∧ σ⁻¹ 1 = 0 ∨ σ⁻¹ 0 = 2 ∧ σ⁻¹ 1 = 1 ∨
        σ⁻¹ 0 = 0 ∧ σ⁻¹ 1 = 2) ∧ Equiv.Perm.sign σ = -1) := by decide
  let eΛ : ↥(Submodule.map s3PadicEmb ⊤) ≃ₗ[ℤ_[3]] (Fin 2 → ℤ_[3]) :=
    (LinearEquiv.ofEq _ (LinearMap.range s3PadicEmb) (Submodule.map_top s3PadicEmb)).trans
      (LinearEquiv.ofInjective s3PadicEmb s3PadicEmb_injective).symm
  have heΛ_of : ∀ (x : ↥(Submodule.map s3PadicEmb ⊤)) {u : Fin 2 → ℤ_[3]},
      (x : Fin 2 → ℚ_[3]) = s3PadicEmb u → eΛ x = u := by
    intro x u hx
    have hmem : s3PadicEmb u ∈ Submodule.map s3PadicEmb ⊤ :=
      Submodule.mem_map.mpr ⟨u, Submodule.mem_top, rfl⟩
    rw [show x = ⟨s3PadicEmb u, hmem⟩ from Subtype.ext hx]
    exact (LinearEquiv.ofInjective s3PadicEmb s3PadicEmb_injective).symm_apply_apply u
  let resL : ℤ_[3] →ₗ[ℤ_[3]] (Fin 1 → ResidueField ℤ_[3]) :=
    { toFun r _ := residue ℤ_[3] r, map_add' _ _ := funext fun _ ↦ map_add _ _ _
      map_smul' r _ := funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        rw [← algebraMap_smul (ResidueField ℤ_[3]) r]; rfl }
  let p0 := LinearMap.proj (R := ℤ_[3]) (φ := fun _ : Fin 2 ↦ ℤ_[3]) 0
  let p1 := LinearMap.proj (R := ℤ_[3]) (φ := fun _ : Fin 2 ↦ ℤ_[3]) 1
  let φ₁ := resL.comp ((p0 - p1).comp eΛ.toLinearMap)
  have hker₁ : LinearMap.ker φ₁ =
      (s3PadicM1.map s3PadicEmb).comap (Submodule.map s3PadicEmb ⊤).subtype := by
    ext x; obtain ⟨u, _, hu⟩ := Submodule.mem_map.mp x.2
    rw [LinearMap.mem_ker, Submodule.mem_comap, funext_iff]
    change (∀ i : Fin 1, residue ℤ_[3] (eΛ x 0 - eΛ x 1) = 0) ↔ _
    rw [heΛ_of x hu.symm]; simp only [forall_const, residue_eq_zero_iff]
    change u 0 - u 1 ∈ maximalIdeal ℤ_[3] ↔ (x : Fin 2 → ℚ_[3]) ∈ s3PadicM1.map s3PadicEmb
    rw [← hu]
    exact ⟨fun hm ↦ Submodule.mem_map.mpr ⟨u, hm, rfl⟩,
      fun hm ↦ let ⟨_, hv, hvu⟩ := Submodule.mem_map.mp hm; (s3PadicEmb_injective hvu) ▸ hv⟩
  have hsurj₁ : Function.Surjective φ₁ := fun w ↦ by
    obtain ⟨r, hr⟩ := residue_surjective (R := ℤ_[3]) (w 0)
    refine ⟨⟨s3PadicEmb ![r, 0], Submodule.mem_map.mpr ⟨![r, 0], Submodule.mem_top, rfl⟩⟩,
      funext fun i ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    change residue ℤ_[3] (eΛ _ 0 - eΛ _ 1) = w 0; rw [heΛ_of _ rfl]; simpa using hr
  let eq₁ := (Submodule.quotEquivOfEq _ _ hker₁.symm).trans (φ₁.quotKerEquivOfSurjective hsurj₁)
  have hρ₁_eq : Nonempty ((latticeQuotientRep s3PadicRep hup s3PadicLattice_stable
      s3PadicSub_stable).Equiv ((ofMatrixGL ρ₁).restrictScalars ℤ_[3])) := by
    refine ⟨Representation.Equiv.mk eq₁ fun σ ↦ LinearMap.ext fun q ↦ ?_⟩
    induction q using Submodule.Quotient.induction_on with | H y =>
      obtain ⟨u, _, hu⟩ := Submodule.mem_map.mp y.2
      have hres_diff : residue ℤ_[3] (s3Lift u (σ⁻¹ 0) - s3Lift u (σ⁻¹ 1)) =
          (Equiv.Perm.sign σ : ℤ) • residue ℤ_[3] (u 0 - u 1) := by
        have s0 : s3Lift u 0 = u 0 := rfl; have s1 : s3Lift u 1 = u 1 := rfl
        have s2 : s3Lift u 2 = -(u 0 + u 1) := rfl
        rcases hperm σ with ⟨⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩, hs⟩ |
            ⟨⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩, hs⟩ <;>
          simp only [hs, Units.val_one, one_zsmul, Units.val_neg, neg_smul, h0, h1, s0, s1, s2] <;>
          try rw [← map_neg (residue ℤ_[3])]
        · exact eq_res ⟨u 1, by ring⟩
        · exact eq_res ⟨-u 0, by ring⟩
        · exact eq_res ⟨0, by ring⟩
        · exact eq_res ⟨-u 1, by ring⟩
        · exact eq_res ⟨u 0, by ring⟩
      have hact : ((⟨s3PadicRep σ y.1, s3PadicLattice_stable σ y.1 y.2⟩ :
          ↥(Submodule.map s3PadicEmb ⊤)) : Fin 2 → ℚ_[3]) =
          s3PadicEmb (fun k ↦ s3Lift u (σ⁻¹ k.castSucc)) := by
        change s3PadicRep σ y.1 = _; rw [← hu, s3PadicAct_eq]
      have heq1 : ∀ z, eq₁ (Submodule.Quotient.mk z) = φ₁ z := fun _ ↦ rfl
      have hφ1 : ∀ z i, φ₁ z i = residue ℤ_[3] (eΛ z 0 - eΛ z 1) := fun _ _ ↦ rfl
      ext i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, latticeQuotientRep_apply_mk]
      rw [heq1, heq1, Representation.restrictScalars_apply, ofMatrixGL_apply_apply,
        Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one, hφ1, hφ1,
        heΛ_of _ hact, heΛ_of y hu.symm]; dsimp only
      rw [show (Fin.castSucc 0 : Fin 3) = 0 from rfl,
        show (Fin.castSucc 1 : Fin 3) = 1 from rfl, hres_diff, zsmul_eq_mul]; congr 1
  let φ₂ := resL.comp (p0.comp (eΛ.toLinearMap.comp (Submodule.inclusion hup)))
  have hker₂ : LinearMap.ker φ₂ = (maximalIdeal ℤ_[3] • Submodule.map s3PadicEmb ⊤).comap
      (s3PadicM1.map s3PadicEmb).subtype := by
    ext x; obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp x.2
    rw [LinearMap.mem_ker, Submodule.mem_comap, funext_iff]
    change (∀ _ : Fin 1, residue ℤ_[3] (eΛ (Submodule.inclusion hup x) 0) = 0) ↔
      (x : Fin 2 → ℚ_[3]) ∈ maximalIdeal ℤ_[3] • Submodule.map s3PadicEmb ⊤
    rw [heΛ_of (Submodule.inclusion hup x) hu_eq.symm, ← hu_eq]
    simp only [forall_const, residue_eq_zero_iff]; refine ⟨fun hu0 ↦ ?_, fun hy ↦ ?_⟩
    · have hu1 : u 1 ∈ maximalIdeal ℤ_[3] :=
        (show u 1 = u 0 - (u 0 - u 1) by ring) ▸ (maximalIdeal ℤ_[3]).sub_mem hu0 hu
      have hu_decomp : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [show s3PadicEmb u = u 0 • s3PadicEmb (Pi.single 0 1) +
          u 1 • s3PadicEmb (Pi.single 1 1) by rw [← map_smul, ← map_smul, ← map_add, ← hu_decomp]]
      exact Submodule.add_mem _
        (Submodule.smul_mem_smul hu0 (Submodule.mem_map.mpr ⟨_, Submodule.mem_top, rfl⟩))
        (Submodule.smul_mem_smul hu1 (Submodule.mem_map.mpr ⟨_, Submodule.mem_top, rfl⟩))
    · obtain ⟨a, ha, ha0⟩ := s3Padic_smul_fst_mem hy
      exact (PadicInt.coe_inj.mp (show ((u 0 : ℤ_[3]) : ℚ_[3]) = a by simpa [s3PadicEmb] using ha0))
        ▸ ha
  have hsurj₂ : Function.Surjective φ₂ := fun w ↦ by
    obtain ⟨r, hr⟩ := residue_surjective (R := ℤ_[3]) (w 0)
    have hrm : (fun _ : Fin 2 ↦ r) ∈ s3PadicM1 := by
      change r - r ∈ maximalIdeal ℤ_[3]; rw [sub_self]; exact (maximalIdeal ℤ_[3]).zero_mem
    refine ⟨⟨s3PadicEmb (fun _ ↦ r), Submodule.mem_map.mpr ⟨_, hrm, rfl⟩⟩, funext fun i ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    change residue ℤ_[3] (eΛ _ 0) = w 0; rw [heΛ_of _ rfl]; exact hr
  let eq₂ := (Submodule.quotEquivOfEq _ _ hker₂.symm).trans (φ₂.quotKerEquivOfSurjective hsurj₂)
  have hρ₂_eq : Nonempty ((latticeQuotientRep s3PadicRep s3Padic_smul_le s3PadicSub_stable
      (maximalIdeal_smul_stable s3PadicRep s3PadicLattice_stable)).Equiv
      ((ofMatrixGL ρ₂).restrictScalars ℤ_[3])) := by
    refine ⟨Representation.Equiv.mk eq₂ fun σ ↦ LinearMap.ext fun q ↦ ?_⟩
    induction q using Submodule.Quotient.induction_on with | H y =>
      obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp y.2
      have hres_eq : residue ℤ_[3] (s3Lift u (σ⁻¹ 0)) = residue ℤ_[3] (u 0) :=
        sub_eq_zero.mp ((map_sub (residue ℤ_[3]) _ _).symm.trans
          ((residue_eq_zero_iff _).mpr (s3Padic_lift_sub_mem hu _)))
      have hact : ((⟨s3PadicRep σ y.1, s3PadicSub_stable σ y.1 y.2⟩ :
          ↥(s3PadicM1.map s3PadicEmb)) : Fin 2 → ℚ_[3]) =
          s3PadicEmb (fun k ↦ s3Lift u (σ⁻¹ k.castSucc)) := by
        change s3PadicRep σ y.1 = _; rw [← hu_eq, s3PadicAct_eq]
      have heq2 : ∀ z, eq₂ (Submodule.Quotient.mk z) = φ₂ z := fun _ ↦ rfl
      have hφ2 : ∀ z i, φ₂ z i = residue ℤ_[3] (eΛ (Submodule.inclusion hup z) 0) := fun _ _ ↦ rfl
      ext i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, latticeQuotientRep_apply_mk]
      rw [heq2, heq2, Representation.restrictScalars_apply, ofMatrixGL_apply_apply,
        Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one, hφ2, hφ2, heΛ_of _ hact,
        heΛ_of (Submodule.inclusion hup y) hu_eq.symm,
        show (Fin.castSucc 0 : Fin 3) = 0 from rfl, hres_eq]; simp [ρ₂]
  have := s3PadicRep_isIrreducible; have := s3PadicLattice_full
  exact ⟨Equiv.Perm (Fin 3), inferInstance, s3PadicRep, s3PadicRep_isIrreducible,
    Submodule.map s3PadicEmb ⊤, s3PadicLattice_full, s3PadicLattice_stable, ρ₁, ρ₂,
    ⟨s3PadicM1.map s3PadicEmb, s3PadicSub_stable, s3Padic_smul_le, hup, hρ₁_eq, hρ₂_eq⟩,
    exists_nonzero_hom_firstCohomology_of_semisimplification s3PadicRep
      (Submodule.map s3PadicEmb ⊤) s3PadicLattice_stable ρ₁ ρ₂
      (Or.inl ⟨_, s3PadicSub_stable, s3Padic_smul_le, hup, hρ₁_eq, hρ₂_eq⟩)⟩

end PadicLatticeWitness

end GaloisDeformation
