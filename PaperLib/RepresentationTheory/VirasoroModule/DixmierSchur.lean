module

public import PaperLib.RepresentationTheory.VirasoroModule.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# Countable Dixmier–Schur Lemma and Central Characters of Irreducible Lie Modules

Over an uncountable algebraically closed field `K` (such as `ℂ`), if an associative `K`-algebra `A`
admits a countable `K`-spanning set, then every `A`-linear endomorphism of a simple `A`-module `M`
is a `K`-scalar multiple of the identity, so every central element of `A` acts by a unique scalar
on `M`. Applied to `UniversalEnvelopingAlgebra K L` for any countably spanned `K`-Lie algebra `L`,
every element of `LieAlgebra.center K L` (in particular `VirasoroAlgebra.central K`) acts by a
unique central charge on every irreducible module.

## Main declarations

* `Module.End.eq_smul_id_of_isSimpleModule_of_countable_span`
* `Subalgebra.existsUnique_center_smul_eq_of_isSimpleModule`
* `UniversalEnvelopingAlgebra.countable_span_top`
* `LieModule.existsUnique_central_lie_eq_smul_of_isIrreducible`
* `VirasoroAlgebra.existsUnique_central_lie_eq_smul_of_isIrreducible`
-/

public section

open Cardinal Polynomial
open TauCeti.UniversalEnvelopingAlgebra (asModule asModule_smul_def asModule_ι_smul
  induction_ι isScalarTower_asModule isIrreducible_iff_isSimpleModule)

section DixmierSchur

private lemma smulCommClass_of_algebra_scalarTower {K A M : Type*} [CommSemiring K] [Semiring A]
    [Algebra K A] [AddCommMonoid M] [Module K M] [Module A M] [IsScalarTower K A M] :
    SMulCommClass A K M where
  smul_comm a k m := by
    rw [← algebraMap_smul A k m, ← algebraMap_smul A k (a • m), smul_smul, smul_smul,
      Algebra.commutes]

private lemma aeval_ne_zero_of_notMem_range {K D : Type*} [Field K] [IsAlgClosed K]
    [DivisionRing D] [Algebra K D] {t : D} (ht : t ∉ Set.range (algebraMap K D))
    {P : K[X]} (hP : P ≠ 0) : Polynomial.aeval t P ≠ 0 := by
  suffices ∀ n : ℕ, ∀ Q : K[X], Q.natDegree = n → Q ≠ 0 → Polynomial.aeval t Q ≠ 0 from
    this P.natDegree P rfl hP
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q hdeg hQ0
    by_cases h0 : Q.degree = 0
    · have hQC := Polynomial.eq_C_of_degree_eq_zero h0
      rw [hQC, Polynomial.aeval_C]
      intro haev
      have hc : Q.coeff 0 = 0 :=
        RingHom.injective (algebraMap K D) (haev.trans (map_zero (algebraMap K D)).symm)
      exact hQ0 (by rw [hQC, hc, map_zero])
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q h0
      obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hXr : (X - C r : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hR0 : R ≠ 0 := fun hR ↦ hQ0 (by rw [hQR, hR, mul_zero])
      have hdegR : R.natDegree < n := by
        rw [← hdeg, hQR, Polynomial.natDegree_mul hXr hR0, Polynomial.natDegree_X_sub_C]
        omega
      rw [hQR, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      refine mul_ne_zero ?_ (ih R.natDegree hdegR R rfl hR0)
      exact fun hsub ↦ ht ⟨r, (sub_eq_zero.mp hsub).symm⟩

private lemma linearIndependent_inv_sub_of_notMem_range {K D : Type*} [Field K] [IsAlgClosed K]
    [DivisionRing D] [Algebra K D] {t : D} (ht : t ∉ Set.range (algebraMap K D)) :
    LinearIndependent K (fun α : K ↦ (t - algebraMap K D α)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro S c hsum α₀ hα₀
  let Q (α : K) : K[X] := ∏ β ∈ S.erase α, (X - C β)
  let Ptot : K[X] := ∏ β ∈ S, (X - C β)
  have hterm : ∀ α ∈ S,
      Polynomial.aeval t Ptot * (c α • (t - algebraMap K D α)⁻¹) =
        Polynomial.aeval t (C (c α) * Q α) := by
    intro α hα
    have hfac : Ptot = Q α * (X - C α) := by
      dsimp [Ptot, Q]
      rw [mul_comm, Finset.mul_prod_erase S (fun β ↦ X - C β) hα]
    have hne : t - algebraMap K D α ≠ 0 := fun h ↦ ht ⟨α, (sub_eq_zero.mp h).symm⟩
    rw [Algebra.smul_def, ← mul_assoc,
      show Polynomial.aeval t Ptot * algebraMap K D (c α) =
        algebraMap K D (c α) * Polynomial.aeval t Ptot from (Algebra.commutes (c α) _).symm,
      hfac, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      mul_assoc (algebraMap K D (c α)), mul_assoc (Polynomial.aeval t (Q α)),
      mul_inv_cancel₀ hne, mul_one, map_mul, Polynomial.aeval_C]
  have hmul0 : Polynomial.aeval t (∑ α ∈ S, C (c α) * Q α) = 0 := by
    rw [map_sum, ← Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, mul_zero]
  have hP0 : (∑ α ∈ S, C (c α) * Q α : K[X]) = 0 := by
    by_contra hne
    exact aeval_ne_zero_of_notMem_range ht hne hmul0
  have hev := congrArg (Polynomial.evalRingHom α₀) hP0
  rw [map_zero, map_sum, Finset.sum_eq_single α₀] at hev
  · rw [map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev
    have hprod_ne : (∏ x ∈ S.erase α₀, (Polynomial.evalRingHom α₀) (X - C x)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro β hβ
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_ne_zero]
      exact (Finset.ne_of_mem_erase hβ).symm
    exact (mul_eq_zero.mp hev).resolve_right hprod_ne
  · intro α _ hne
    rw [map_mul, map_prod]
    have hmem : α₀ ∈ S.erase α := Finset.mem_erase.mpr ⟨hne.symm, hα₀⟩
    have h0 : (Polynomial.evalRingHom α₀) (X - C α₀) = 0 := by simp
    rw [← Finset.mul_prod_erase _ _ hmem, h0, zero_mul, mul_zero]
  · intro hnot; exact absurd hα₀ hnot

/-- **Countable Dixmier–Schur lemma**: over an uncountable algebraically closed field `K`, every
`A`-linear endomorphism of a simple module `M` over a countably `K`-spanned `K`-algebra `A` is a
`K`-scalar multiple of the identity. -/
theorem Module.End.eq_smul_id_of_isSimpleModule_of_countable_span
    {K : Type*} {A : Type*} {M : Type*} [Field K] [IsAlgClosed K] [Uncountable K]
    [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [IsSimpleModule A M] (hA : ∃ s : Set A, s.Countable ∧ Submodule.span K s = ⊤)
    (φ : Module.End A M) : ∃ c : K, φ = c • LinearMap.id := by
  classical
  let _ : SMulCommClass A K M := smulCommClass_of_algebra_scalarTower
  let _ : DivisionRing (Module.End A M) := Module.End.instDivisionRing
  have _ : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hspan_top : Submodule.span A ({m₀} : Set M) = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span A ({m₀} : Set M)) with hbot | htop
    · exact absurd
        ((Submodule.mem_bot A).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton m₀))) hm₀
    · exact htop
  let ev : A →ₗ[K] M :=
    { toFun a := a • m₀
      map_add' a b := add_smul a b m₀
      map_smul' r a := by rw [RingHom.id_apply, smul_assoc] }
  have hev_surj : Function.Surjective ev := fun m ↦
    Submodule.mem_span_singleton.mp (hspan_top ▸ Submodule.mem_top (x := m))
  obtain ⟨s, hs_cnt, hs_span⟩ := hA
  have hM_span : Submodule.span K (ev '' s) = ⊤ := by
    rw [← Submodule.map_span, hs_span, Submodule.map_top, LinearMap.range_eq_top.mpr hev_surj]
  have hrankM : Module.rank K M ≤ ℵ₀ := by
    rw [← rank_top, ← hM_span]
    exact (rank_span_le (ev '' s)).trans (Cardinal.mk_le_aleph0_iff.mpr (hs_cnt.image ev))
  let evEnd : Module.End A M →ₗ[K] M :=
    { toFun ψ := ψ m₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hevEnd_inj : Function.Injective evEnd := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ψ hψ
    have htop_ker : (⊤ : Submodule A M) ≤ LinearMap.ker ψ := by
      rw [← hspan_top, Submodule.span_singleton_le_iff_mem]; exact hψ
    ext m; exact htop_ker Submodule.mem_top
  have hrankD : Module.rank K (Module.End A M) ≤ ℵ₀ :=
    (LinearMap.rank_le_of_injective evEnd hevEnd_inj).trans hrankM
  by_contra hnot
  have hnot_range : φ ∉ Set.range (algebraMap K (Module.End A M)) := by
    rintro ⟨c, rfl⟩; exact hnot ⟨c, rfl⟩
  have hcard := (linearIndependent_inv_sub_of_notMem_range hnot_range).cardinal_lift_le_rank
  have hle : Cardinal.lift (#K) ≤ ℵ₀ :=
    hcard.trans (by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hrankD)
  have hgt : ℵ₀ < Cardinal.lift (#K) := by
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.mpr Cardinal.aleph0_lt_mk
  exact not_lt_of_ge hle hgt

/-- Every central element of a countably `K`-spanned `K`-algebra `A` acts by a unique `K`-scalar
on any simple `A`-module over an uncountable algebraically closed field `K`. -/
theorem Subalgebra.existsUnique_center_smul_eq_of_isSimpleModule
    {K : Type*} {A : Type*} {M : Type*} [Field K] [IsAlgClosed K] [Uncountable K]
    [Ring A] [Algebra K A] [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [IsSimpleModule A M] (hA : ∃ s : Set A, s.Countable ∧ Submodule.span K s = ⊤)
    {z : A} (hz : z ∈ Subalgebra.center K A) : ∃! c : K, ∀ m : M, z • m = c • m := by
  have _ : Nontrivial M := IsSimpleModule.nontrivial A M
  let φ : Module.End A M :=
    { toFun m := z • m
      map_add' m₁ m₂ := smul_add z m₁ m₂
      map_smul' a m := by
        rw [RingHom.id_apply, smul_smul, ← Subalgebra.mem_center_iff.mp hz a, ← smul_smul] }
  obtain ⟨c, hc⟩ := Module.End.eq_smul_id_of_isSimpleModule_of_countable_span hA φ
  refine ⟨c, fun m ↦ LinearMap.congr_fun hc m, fun c' hc' ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hcm₀ : z • m₀ = c • m₀ := LinearMap.congr_fun hc m₀
  have heq : (c' - c) • m₀ = 0 := by rw [sub_smul, ← hc' m₀, ← hcm₀, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hm₀)

/-- If a `K`-Lie algebra `L` has a countable `K`-spanning set, then its universal enveloping
algebra `UniversalEnvelopingAlgebra K L` also has a countable `K`-spanning set. -/
theorem UniversalEnvelopingAlgebra.countable_span_top {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (hL : ∃ s : Set L, s.Countable ∧ Submodule.span K s = ⊤) :
    ∃ t : Set (UniversalEnvelopingAlgebra K L),
      t.Countable ∧ Submodule.span K t = ⊤ := by
  obtain ⟨s, hs_cnt, hs_span⟩ := hL
  have _ : Countable s := hs_cnt.to_subtype
  let wordProd : List s → UniversalEnvelopingAlgebra K L :=
    fun w ↦ (w.map fun x ↦ UniversalEnvelopingAlgebra.ι K x.1).prod
  refine ⟨Set.range wordProd, Set.countable_range wordProd, ?_⟩
  rw [eq_top_iff]
  let S : Subalgebra K (UniversalEnvelopingAlgebra K L) :=
    { __ := Submodule.span K (Set.range wordProd)
      one_mem' := Submodule.subset_span ⟨[], rfl⟩
      mul_mem' {a b} ha hb := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨w₁, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨w₂, rfl⟩
            exact Submodule.subset_span ⟨w₁ ++ w₂, by simp [wordProd]⟩
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
          · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
        · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu
      algebraMap_mem' r := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], rfl⟩) }
  have hι_mem : ∀ x : L, UniversalEnvelopingAlgebra.ι K x ∈ S.toSubmodule := by
    intro x
    have hx : x ∈ Submodule.span K s := hs_span ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy; exact Submodule.subset_span ⟨[⟨y, hy⟩], by simp [wordProd]⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu
  suffices ∀ u, u ∈ S.toSubmodule from fun u _ ↦ this u
  intro u
  induction u using induction_ι with
  | algebraMap r => exact S.algebraMap_mem r
  | ι x => exact hι_mem x
  | mul a b ha hb => exact S.mul_mem ha hb
  | add a b ha hb => exact S.add_mem ha hb

/-- Every central element of a countably `K`-spanned Lie algebra `L` acts by a unique `K`-scalar
on any irreducible `L`-module over an uncountable algebraically closed field `K`. -/
theorem LieModule.existsUnique_central_lie_eq_smul_of_isIrreducible
    {K L M : Type*} [Field K] [IsAlgClosed K] [Uncountable K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [LieModule.IsIrreducible K L M] (hL : ∃ s : Set L, s.Countable ∧ Submodule.span K s = ⊤)
    {z : L} (hz : z ∈ LieAlgebra.center K L) : ∃! θ : K, ∀ m : M, ⁅z, m⁆ = θ • m := by
  let _ : Module (UniversalEnvelopingAlgebra K L) M := asModule K L M
  have _ : IsScalarTower K (UniversalEnvelopingAlgebra K L) M := isScalarTower_asModule K L M
  have _ : IsSimpleModule (UniversalEnvelopingAlgebra K L) M :=
    (isIrreducible_iff_isSimpleModule (asModule_ι_smul K L M)).mp ‹_›
  let _ : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  have hz_center : UniversalEnvelopingAlgebra.ι K z ∈
      Subalgebra.center K (UniversalEnvelopingAlgebra K L) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
    intro x
    have hzx : ⁅z, x⁆ = 0 := by
      rw [← lie_skew z x, (LieModule.mem_maxTrivSubmodule K L L z).mp hz x, neg_zero]
    rw [← (UniversalEnvelopingAlgebra.ι K).map_lie, hzx, map_zero]
  obtain ⟨θ, hθ, huniq⟩ := Subalgebra.existsUnique_center_smul_eq_of_isSimpleModule (M := M)
    (UniversalEnvelopingAlgebra.countable_span_top hL) hz_center
  refine ⟨θ, fun m ↦ ?_, fun θ' hθ' ↦ huniq θ' fun m ↦ ?_⟩
  · rw [← asModule_ι_smul K L M z m]; exact hθ m
  · rw [asModule_ι_smul K L M z m]; exact hθ' m

/-- On every irreducible `VirasoroAlgebra K`-module over an uncountable algebraically closed
characteristic-zero field `K`, the central element `central K` acts by a unique scalar `θ : K`. -/
theorem VirasoroAlgebra.existsUnique_central_lie_eq_smul_of_isIrreducible
    {K M : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [AddCommGroup M] [Module K M] [LieRingModule (VirasoroAlgebra K) M]
    [LieModule K (VirasoroAlgebra K) M] [LieModule.IsIrreducible K (VirasoroAlgebra K) M] :
    ∃! θ : K, ∀ m : M, ⁅VirasoroAlgebra.central K, m⁆ = θ • m :=
  LieModule.existsUnique_central_lie_eq_smul_of_isIrreducible
    (VirasoroAlgebra.countable_span_top K) VirasoroAlgebra.central_mem_center

end DixmierSchur
