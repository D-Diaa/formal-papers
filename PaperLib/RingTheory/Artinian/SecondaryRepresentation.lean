module

public import PaperLib.RingTheory.Support.Cosupport
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Secondary Modules and Secondary Representations

Foundational theory of secondary modules and secondary representations over commutative rings,
dual to primary decomposition and associated primes, verified under standard Lean axioms:

1. **Secondary modules** (`Module.IsSecondary`, `Module.IsPSecondary`): nontrivial modules on
   which every scalar acts surjectively or nilpotently, primality of $\sqrt{\mathrm{Ann}_R(M)}$,
   quotient and equivalence stability, and $\mathfrak{p} \in \mathrm{Att}_R(M)$ over Noetherian
   rings.
2. **Secondary decompositions**: existence of finite and minimal decompositions for Artinian
   modules (`IsArtinian.exists_secondary_decomposition`,
   `IsArtinian.exists_minimal_secondary_decomposition`), first uniqueness
   (`Module.attachedPrimes_eq_image_of_isMinimalSecondary`), quotient realization
   (`IsArtinian.exists_quotient_isPSecondary_of_mem_attachedPrimes`).
3. **Artinian modules over Noetherian rings**: finiteness and nonemptiness of $\mathrm{Att}_R(M)$
   (`IsArtinian.finite_attachedPrimes`, `IsArtinian.nonempty_attachedPrimes_of_nontrivial`,
   `IsArtinian.attachedPrimes_eq_empty_iff`), annihilator radical bounds, and
   `IsArtinian.isFiniteLength_tfae`.

## Main declarations

- `Module.IsSecondary`, `Module.isSecondary_def`, `Module.IsSecondary.nontrivial`,
  `Module.isSecondary_iff_mem_radical`, `Module.IsPSecondary`, `Module.isPSecondary_def`,
  `Module.IsPSecondary.isPrime`, `Module.IsPSecondary.isSecondary`,
  `Module.IsPSecondary.radical_annihilator`, `Module.IsSecondary.isPrime_radical_annihilator`,
  `Module.IsSecondary.isPSecondary_radical_annihilator`, `Module.isPSecondary_iff`,
  `LinearEquiv.isSecondary_iff`, `LinearEquiv.isPSecondary_iff`, `Module.IsPSecondary.quotient`,
  `Module.IsPSecondary.mem_attachedPrimes`, `IsArtinian.exists_secondary_decomposition`,
  `IsArtinian.exists_minimal_secondary_decomposition`,
  `Module.attachedPrimes_subset_image_of_isSecondary`,
  `Module.attachedPrimes_eq_image_of_isMinimalSecondary`,
  `IsArtinian.exists_quotient_isPSecondary_of_mem_attachedPrimes`,
  `IsArtinian.finite_attachedPrimes`, `IsArtinian.finite_attachedPrimeSpectrum`,
  `IsArtinian.nonempty_attachedPrimes_of_nontrivial`, `IsArtinian.attachedPrimes_eq_empty_iff`,
  `IsArtinian.radical_annihilator_eq_iInf_attachedPrimes`,
  `IsArtinian.exists_pow_iInf_attachedPrimes_le_annihilator`, `IsArtinian.isFiniteLength_tfae`,
  `IsArtinian.isFiniteLength_iff_cosupport_subset_maximal`,
  `IsArtinian.isFiniteLength_iff_attachedPrimeSpectrum_subset_maximal`,
  `IsArtinian.cosupport_subset_maximal_iff_attachedPrimeSpectrum_subset_maximal`
-/

public section

open scoped Pointwise TensorProduct

/-! ### Secondary and $\mathfrak{p}$-secondary modules -/

section Secondary

namespace Module

variable {R : Type*} [CommRing R]

private lemma lsmul_pow_apply {M : Type*} [AddCommGroup M] [Module R M]
    (r : R) (n : ℕ) (m : M) : (LinearMap.lsmul R M r ^ n) m = r ^ n • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.lsmul_apply, ih, pow_succ', mul_smul]

private lemma lsmul_pow_eq_lsmul {M : Type*} [AddCommGroup M] [Module R M]
    (r : R) (n : ℕ) : LinearMap.lsmul R M r ^ n = LinearMap.lsmul R M (r ^ n) :=
  LinearMap.ext (lsmul_pow_apply r n)

variable (R) in
/-- An $R$-module $M$ over a commutative ring $R$ is *secondary* if $M \ne 0$ and for every
$r \in R$, multiplication by $r$ on $M$ is either surjective or nilpotent. -/
def IsSecondary (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧
    ∀ r : R, Function.Surjective (LinearMap.lsmul R M r) ∨
      ∃ n : ℕ, (LinearMap.lsmul R M r) ^ n = 0

/-- Definitional unfolding of `Module.IsSecondary`. -/
theorem isSecondary_def {M : Type*} [AddCommGroup M] [Module R M] :
    IsSecondary R M ↔ Nontrivial M ∧
      ∀ r : R, Function.Surjective (LinearMap.lsmul R M r) ∨
        ∃ n : ℕ, (LinearMap.lsmul R M r) ^ n = 0 := Iff.rfl

/-- A secondary module is nontrivial. -/
theorem IsSecondary.nontrivial {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsSecondary R M) : Nontrivial M := hM.1

/-- An $R$-module $M$ is secondary if and only if $M$ is nontrivial and every $r \in R$ acts
either surjectively on $M$ or lies in $\sqrt{\mathrm{Ann}_R(M)}$. -/
theorem isSecondary_iff_mem_radical {M : Type*} [AddCommGroup M] [Module R M] :
    IsSecondary R M ↔ Nontrivial M ∧
      ∀ r : R, Function.Surjective (LinearMap.lsmul R M r) ∨
        r ∈ (Module.annihilator R M).radical := by
  rw [isSecondary_def]
  refine and_congr_right fun _ ↦ forall_congr' fun r ↦ or_congr_right ?_
  simp only [Ideal.mem_radical_iff, Module.mem_annihilator_iff_lsmul_eq_zero]
  exact exists_congr fun n ↦ by rw [lsmul_pow_eq_lsmul]

/-- An $R$-module $M$ is *$\mathfrak{p}$-secondary* for an ideal $\mathfrak{p} \le R$ if
$\mathfrak{p}$ is prime, $M$ is secondary, and $\sqrt{\mathrm{Ann}_R(M)} = \mathfrak{p}$. -/
def IsPSecondary (p : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  p.IsPrime ∧ IsSecondary R M ∧ (Module.annihilator R M).radical = p

/-- Definitional unfolding of `Module.IsPSecondary`. -/
theorem isPSecondary_def {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] :
    IsPSecondary p M ↔ p.IsPrime ∧ IsSecondary R M ∧ (Module.annihilator R M).radical = p :=
  Iff.rfl

/-- If `Module.IsPSecondary p M`, then `p` is a prime ideal. -/
theorem IsPSecondary.isPrime {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsPSecondary p M) : p.IsPrime := hM.1

/-- If `Module.IsPSecondary p M`, then $M$ is secondary over $R$. -/
theorem IsPSecondary.isSecondary {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsPSecondary p M) : IsSecondary R M := hM.2.1

/-- If `Module.IsPSecondary p M`, then $\sqrt{\mathrm{Ann}_R(M)} = p$. -/
theorem IsPSecondary.radical_annihilator {p : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsPSecondary p M) : (Module.annihilator R M).radical = p := hM.2.2

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If $M$ is secondary over $R$, then $\sqrt{\mathrm{Ann}_R(M)}$ is a prime ideal of $R$. -/
theorem IsSecondary.isPrime_radical_annihilator (hM : IsSecondary R M) :
    (Module.annihilator R M).radical.IsPrime := by
  have hnt : Nontrivial M := hM.nontrivial
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_radical_iff]
    rintro ⟨n, hn⟩
    rw [one_pow] at hn
    exact absurd (Module.annihilator_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr hn))
      (not_subsingleton_iff_nontrivial.mpr hnt)
  · by_cases ha : a ∈ (Module.annihilator R M).radical
    · exact Or.inl ha
    · right
      have hsurj : Function.Surjective (LinearMap.lsmul R M a) :=
        ((isSecondary_iff_mem_radical.mp hM).2 a).resolve_right ha
      obtain ⟨n, hn⟩ := hab
      rw [mul_pow, Module.mem_annihilator] at hn
      refine ⟨n, Module.mem_annihilator.mpr fun m ↦ ?_⟩
      have hsurjn : Function.Surjective (LinearMap.lsmul R M (a ^ n)) := by
        rw [← lsmul_pow_eq_lsmul, FunLike.coe_pow_eq_iterate]
        exact hsurj.iterate n
      obtain ⟨x, rfl⟩ := hsurjn m
      change b ^ n • (a ^ n • x) = 0
      rw [← mul_smul, mul_comm]
      exact hn x

/-- Every secondary $R$-module $M$ is $\sqrt{\mathrm{Ann}_R(M)}$-secondary. -/
theorem IsSecondary.isPSecondary_radical_annihilator (hM : IsSecondary R M) :
    IsPSecondary (Module.annihilator R M).radical M :=
  ⟨hM.isPrime_radical_annihilator, hM, rfl⟩

/-- `Module.IsPSecondary p M` holds if and only if $M$ is secondary and
$\sqrt{\mathrm{Ann}_R(M)} = p$. -/
theorem isPSecondary_iff {p : Ideal R} :
    IsPSecondary p M ↔ IsSecondary R M ∧ (Module.annihilator R M).radical = p :=
  ⟨fun h ↦ h.2, fun ⟨hM, hrad⟩ ↦ ⟨hrad ▸ hM.isPrime_radical_annihilator, hM, hrad⟩⟩

private lemma isSecondary_of_linearEquiv (e : M ≃ₗ[R] N) (hM : IsSecondary R M) :
    IsSecondary R N := by
  obtain ⟨⟨x, y, hxy⟩, hMr⟩ := hM
  refine ⟨⟨⟨e x, e y, fun h ↦ hxy (e.injective h)⟩⟩, fun r ↦ ?_⟩
  rcases hMr r with hsurj | ⟨n, hn⟩
  · left
    intro b
    obtain ⟨a, ha⟩ := hsurj (e.symm b)
    exact ⟨e a, by
      change r • e a = b
      rw [← map_smul]
      exact (congrArg e ha).trans (e.apply_symm_apply b)⟩
  · right
    refine ⟨n, LinearMap.ext fun b ↦ ?_⟩
    have hfn : r ^ n • e.symm b = 0 :=
      (lsmul_pow_apply (R := R) r n (e.symm b)).symm.trans (LinearMap.congr_fun hn (e.symm b))
    rw [lsmul_pow_apply, ← e.apply_symm_apply b, ← map_smul, hfn, map_zero, LinearMap.zero_apply]

end Module

namespace LinearEquiv

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Being secondary transfers across $R$-linear equivalences. -/
theorem isSecondary_iff (e : M ≃ₗ[R] N) :
    Module.IsSecondary R M ↔ Module.IsSecondary R N :=
  ⟨Module.isSecondary_of_linearEquiv e, Module.isSecondary_of_linearEquiv e.symm⟩

/-- Being $\mathfrak{p}$-secondary transfers across $R$-linear equivalences. -/
theorem isPSecondary_iff {p : Ideal R} (e : M ≃ₗ[R] N) :
    Module.IsPSecondary p M ↔ Module.IsPSecondary p N := by
  rw [Module.isPSecondary_iff, Module.isPSecondary_iff, LinearEquiv.isSecondary_iff e,
    e.annihilator_eq]

end LinearEquiv

namespace Module

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Any nonzero quotient $S / K$ ($K < \top$) of a $\mathfrak{p}$-secondary module $S$ is again
$\mathfrak{p}$-secondary. -/
theorem IsPSecondary.quotient {p : Ideal R} {S : Type*} [AddCommGroup S] [Module R S]
    (hS : IsPSecondary p S) {K : Submodule R S} (hK : K < ⊤) :
    IsPSecondary p (S ⧸ K) := by
  obtain ⟨hp, hsec, hrad⟩ := hS
  have hnt : Nontrivial (S ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hK.ne_top
  have hsecQ : IsSecondary R (S ⧸ K) := by
    refine ⟨hnt, fun r ↦ ?_⟩
    rcases hsec.2 r with hsurj | ⟨n, hn⟩
    · left
      intro q
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective K q
      obtain ⟨s', hs'⟩ := hsurj s
      exact ⟨Submodule.Quotient.mk s', by
        rw [LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul, show r • s' = s from hs']⟩
    · right
      refine ⟨n, LinearMap.ext fun q ↦ ?_⟩
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective K q
      have hsn : r ^ n • s = 0 :=
        (lsmul_pow_apply (R := R) r n s).symm.trans (LinearMap.congr_fun hn s)
      rw [lsmul_pow_apply, ← Submodule.Quotient.mk_smul, hsn, Submodule.Quotient.mk_zero,
        LinearMap.zero_apply]
  refine ⟨hp, hsecQ, le_antisymm ?_ ?_⟩
  · rintro r ⟨n, hn⟩
    by_contra hrp
    rw [← hrad] at hrp
    have hsurj : Function.Surjective (LinearMap.lsmul R S r) :=
      ((isSecondary_iff_mem_radical.mp hsec).2 r).resolve_right hrp
    have hsurjn : Function.Surjective (LinearMap.lsmul R S (r ^ n)) := by
      rw [← lsmul_pow_eq_lsmul, FunLike.coe_pow_eq_iterate]
      exact hsurj.iterate n
    obtain ⟨y, hy⟩ := exists_ne (0 : S ⧸ K)
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective K y
    obtain ⟨s', hs'⟩ := hsurjn s
    have hzero : r ^ n • Submodule.Quotient.mk s' = (0 : S ⧸ K) :=
      Module.mem_annihilator.mp hn (Submodule.Quotient.mk s')
    rw [← Submodule.Quotient.mk_smul, show r ^ n • s' = s from hs'] at hzero
    exact hy hzero
  · rw [← hrad]
    exact Ideal.radical_mono (K.mkQ.annihilator_le_of_surjective (Submodule.mkQ_surjective K))

/-- Over a Noetherian ring $R$, the prime $\mathfrak{p}$ of a $\mathfrak{p}$-secondary module $M$
belongs to $\mathrm{Att}_R(M)$ (realized by $M / \mathfrak{p} M$). -/
theorem IsPSecondary.mem_attachedPrimes [IsNoetherianRing R] {p : Ideal R}
    (hM : IsPSecondary p M) : p ∈ attachedPrimes R M := by
  obtain ⟨hp, hsec, hrad⟩ := hM
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge (IsNoetherian.noetherian p)
  have hpow_bot : p ^ k • (⊤ : Submodule R M) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    exact fun r hr m _ ↦ Module.mem_annihilator.mp (hk hr) m
  have hlt : p • (⊤ : Submodule R M) < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hpow_top : ∀ j : ℕ, p ^ j • (⊤ : Submodule R M) = ⊤ := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, Submodule.mul_smul, htop, ih]
    have hbot_eq_top : (⊥ : Submodule R M) = ⊤ := hpow_bot.symm.trans (hpow_top k)
    have hsubM : Subsingleton M := ⟨fun x y ↦ by
      have hx : x ∈ (⊥ : Submodule R M) := hbot_eq_top ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule R M) := hbot_eq_top ▸ Submodule.mem_top
      simp only [Submodule.mem_bot] at hx hy; rw [hx, hy]⟩
    exact absurd hsubM (not_subsingleton_iff_nontrivial.mpr hsec.1)
  have hann_le : Module.annihilator R (M ⧸ (p • (⊤ : Submodule R M))) ≤ p :=
    Ideal.le_radical.trans (IsPSecondary.quotient ⟨hp, hsec, hrad⟩ hlt).radical_annihilator.le
  rw [mem_attachedPrimes_iff, isAttachedPrime_def]
  refine ⟨hp, p • (⊤ : Submodule R M), le_antisymm ?_ hann_le⟩
  intro r hr
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

end Module

end Secondary

/-! ### Existence and uniqueness of secondary representations -/

section Decomposition

private lemma exists_le_of_finset_iInf_le {R ι : Type*} [CommRing R]
    (t : Finset ι) (f : ι → Ideal R) {p : Ideal R} (hp : p.IsPrime) (h : (⨅ i ∈ t, f i) ≤ p) :
    ∃ i ∈ t, f i ≤ p := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top, top_le_iff] at h
    exact absurd h hp.ne_top
  | @insert i t' hi ih =>
    rw [Finset.iInf_insert] at h
    rcases hp.inf_le.mp h with hi_le | ht'_le
    · exact ⟨i, Finset.mem_insert_self i t', hi_le⟩
    · obtain ⟨j, hj, hj_le⟩ := ih ht'_le; exact ⟨j, Finset.mem_insert_of_mem hj, hj_le⟩

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma exists_finset_sup_isSecondary_of_isArtinian [IsArtinian R M]
    (S : Submodule R M) :
    ∃ s : Finset (Submodule R M), (∀ T ∈ s, Module.IsSecondary R T) ∧ s.sup id = S := by
  refine WellFounded.induction (wellFounded_lt (α := Submodule R M))
    (C := fun K : Submodule R M ↦
      ∃ s : Finset (Submodule R M), (∀ T ∈ s, Module.IsSecondary R T) ∧ s.sup id = K)
    S fun S ih ↦ ?_
  by_cases hbot : S = ⊥
  · exact ⟨∅, fun T hT ↦ absurd hT (Finset.notMem_empty T), by simp [hbot]⟩
  · by_cases hsec : Module.IsSecondary R S
    · exact ⟨{S}, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hsec, by simp⟩
    · have hnt : Nontrivial S := (Submodule.nontrivial_iff_ne_bot (p := S)).mpr hbot
      rw [Module.isSecondary_def, not_and_or] at hsec
      have hnot_all := hsec.resolve_left (not_not.mpr hnt)
      push Not at hnot_all
      obtain ⟨r, hr_not_surj, hr_not_nil⟩ := hnot_all
      let f : Module.End R S := LinearMap.lsmul R S r
      obtain ⟨N, hN⟩ :=
        Filter.eventually_atTop.mp (LinearMap.eventually_codisjoint_ker_pow_range_pow f)
      let n : ℕ := max N 1
      have hn_pos : 1 ≤ n := le_max_right N 1
      have hcod : LinearMap.ker (f ^ n) ⊔ LinearMap.range (f ^ n) = ⊤ :=
        codisjoint_iff.mp (hN n (le_max_left N 1))
      let K₁ : Submodule R M := (LinearMap.ker (f ^ n)).map S.subtype
      let K₂ : Submodule R M := (LinearMap.range (f ^ n)).map S.subtype
      have hK₁_lt : K₁ < S := by
        refine lt_of_le_of_ne (Submodule.map_subtype_le S _) fun heq ↦ hr_not_nil n ?_
        have hker_top : LinearMap.ker (f ^ n) = ⊤ := by
          apply Submodule.map_injective_of_injective S.subtype_injective
          rw [Submodule.map_top, Submodule.range_subtype]; exact heq
        refine LinearMap.ext fun x ↦ ?_
        exact LinearMap.mem_ker.mp (hker_top ▸ (Submodule.mem_top : x ∈ ⊤))
      have hK₂_lt : K₂ < S := by
        refine lt_of_le_of_ne (Submodule.map_subtype_le S _) fun heq ↦ hr_not_surj ?_
        have hrng_top : LinearMap.range (f ^ n) = ⊤ := by
          apply Submodule.map_injective_of_injective S.subtype_injective
          rw [Submodule.map_top, Submodule.range_subtype]; exact heq
        intro y
        obtain ⟨z, hz⟩ := hrng_top ▸ (Submodule.mem_top : y ∈ ⊤)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn_pos
        refine ⟨(f ^ k) z, ?_⟩
        change (f * f ^ k) z = y
        rw [← pow_succ', Nat.add_comm k 1, ← hk, hz]
      obtain ⟨s₁, hs₁_sec, hs₁_sup⟩ := ih K₁ hK₁_lt
      obtain ⟨s₂, hs₂_sec, hs₂_sup⟩ := ih K₂ hK₂_lt
      refine ⟨s₁ ∪ s₂, fun T hT ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hT with hT₁ | hT₂
        · exact hs₁_sec T hT₁
        · exact hs₂_sec T hT₂
      · rw [Finset.sup_union, hs₁_sup, hs₂_sup, ← Submodule.map_sup, hcod, Submodule.map_top,
          Submodule.range_subtype]

private lemma isPSecondary_quotient_erase_sup {s : Finset (Submodule R M)}
    (hsec : ∀ S ∈ s, Module.IsSecondary R S) (htop : s.sup id = ⊤)
    (hmin : ∀ S ∈ s, ¬ (S ≤ (s.erase S).sup id)) {S : Submodule R M} (hSs : S ∈ s) :
    Module.IsPSecondary (Module.annihilator R S).radical (M ⧸ (s.erase S).sup id) := by
  let T : Submodule R M := (s.erase S).sup id
  have hST_top : S ⊔ T = ⊤ := by
    rw [← Finset.insert_erase hSs, Finset.sup_insert, id_eq] at htop; exact htop
  let φ : S →ₗ[R] M ⧸ T := T.mkQ ∘ₗ S.subtype
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective T q
    obtain ⟨x, hx, t, ht, hxt⟩ := Submodule.mem_sup.mp (hST_top ▸ (Submodule.mem_top : m ∈ ⊤))
    refine ⟨⟨x, hx⟩, ?_⟩
    change Submodule.Quotient.mk x = Submodule.Quotient.mk m
    rw [← hxt, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero T).mpr ht, add_zero]
  have hker_lt : LinearMap.ker φ < ⊤ := by
    refine lt_of_le_of_ne le_top fun hker ↦ hmin S hSs fun x hx ↦ ?_
    exact (Submodule.Quotient.mk_eq_zero T).mp (hker ▸ Submodule.mem_top : (⟨x, hx⟩ : S) ∈ _)
  exact (LinearMap.quotKerEquivOfSurjective φ hsurj).isPSecondary_iff.mp
    ((hsec S hSs).isPSecondary_radical_annihilator.quotient hker_lt)

namespace IsArtinian

/-- Every Artinian module over a commutative ring admits a finite secondary decomposition
$M = S_1 + \cdots + S_n$. -/
theorem exists_secondary_decomposition [IsArtinian R M] :
    ∃ s : Finset (Submodule R M), (∀ S ∈ s, Module.IsSecondary R S) ∧ s.sup id = ⊤ :=
  exists_finset_sup_isSecondary_of_isArtinian ⊤

/-- Every Artinian module over a commutative ring admits a minimal finite secondary decomposition
$M = S_1 + \cdots + S_n$ where no $S_i$ is contained in $\sum_{j \ne i} S_j$. -/
theorem exists_minimal_secondary_decomposition [IsArtinian R M] :
    ∃ s : Finset (Submodule R M),
      (∀ S ∈ s, Module.IsSecondary R S) ∧
      s.sup id = ⊤ ∧
      ∀ S ∈ s, ¬ (S ≤ (s.erase S).sup id) := by
  obtain ⟨s₀, hs₀_sec, hs₀_sup⟩ := exists_secondary_decomposition (R := R) (M := M)
  suffices hprune : ∀ n : ℕ, ∀ s : Finset (Submodule R M), s.card = n →
      (∀ S ∈ s, Module.IsSecondary R S) → s.sup id = ⊤ →
      ∃ t : Finset (Submodule R M), (∀ S ∈ t, Module.IsSecondary R S) ∧ t.sup id = ⊤ ∧
        ∀ S ∈ t, ¬ (S ≤ (t.erase S).sup id) from
    hprune s₀.card s₀ rfl hs₀_sec hs₀_sup
  intro n
  induction n with
  | zero =>
    intro s hcard hsec hsup
    rw [Finset.card_eq_zero] at hcard; subst hcard
    exact ⟨∅, hsec, hsup, fun S hS ↦ absurd hS (Finset.notMem_empty S)⟩
  | succ n ih =>
    intro s hcard hsec hsup
    by_cases hmin : ∀ S ∈ s, ¬ (S ≤ (s.erase S).sup id)
    · exact ⟨s, hsec, hsup, hmin⟩
    · push Not at hmin
      obtain ⟨S, hS, hle⟩ := hmin
      have hcard' : (s.erase S).card = n := by
        rw [Finset.card_erase_of_mem hS, hcard, Nat.add_sub_cancel]
      have hsec' : ∀ T ∈ s.erase S, Module.IsSecondary R T :=
        fun T hT ↦ hsec T (Finset.erase_subset S s hT)
      have hsup' : (s.erase S).sup id = ⊤ := by
        have hins : insert S (s.erase S) = s := Finset.insert_erase hS
        rw [← hins, Finset.sup_insert, id_eq] at hsup
        rwa [sup_of_le_right hle] at hsup
      exact ih (s.erase S) hcard' hsec' hsup'

end IsArtinian

namespace Module

/-- For any finite secondary decomposition $M = \sum_{S \in s} S$, every attached prime of $M$
equals $\sqrt{\mathrm{Ann}_R(S)}$ for some $S \in s$. -/
theorem attachedPrimes_subset_image_of_isSecondary {s : Finset (Submodule R M)}
    (hsec : ∀ S ∈ s, IsSecondary R S) (htop : s.sup id = ⊤) :
    attachedPrimes R M ⊆
      (fun S : Submodule R M ↦ (Module.annihilator R S).radical) '' (s : Set (Submodule R M)) := by
  classical
  intro p hp
  rw [mem_attachedPrimes_iff, isAttachedPrime_def] at hp
  obtain ⟨hprime, N, rfl⟩ := hp
  let t : Finset (Submodule R M) := s.filter (fun S ↦ ¬ (S ≤ N))
  have hsup_top : t.sup id ⊔ N = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine Finset.sup_le fun S hS ↦ ?_
    by_cases hSN : S ≤ N
    · exact hSN.trans le_sup_right
    · exact (Finset.le_sup (Finset.mem_filter.mpr ⟨hS, hSN⟩)).trans le_sup_left
  have hinf_le : ⨅ S ∈ t, Module.annihilator R S ≤ Module.annihilator R (M ⧸ N) := by
    intro r hr
    rw [Module.mem_annihilator]
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup_top ▸ (Submodule.mem_top : m ∈ ⊤))
    have hu0 : r • u = 0 := by
      refine Finset.sup_induction (s := t) (f := id)
        (p := fun K : Submodule R M ↦ ∀ x ∈ K, r • x = 0)
        (fun x hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx, smul_zero])
        (fun K₁ hK₁ K₂ hK₂ x hx ↦ ?_) (fun S hSt x hx ↦ ?_) u hu
      · obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
        rw [smul_add, hK₁ x₁ hx₁, hK₂ x₂ hx₂, add_zero]
      · have hSmem : r ∈ Module.annihilator R S := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hr S) hSt
        exact congrArg Subtype.val (Module.mem_annihilator.mp hSmem ⟨x, hx⟩)
    change r • (Submodule.Quotient.mk (u + v) : M ⧸ N) = 0
    rw [← Submodule.Quotient.mk_smul, smul_add, hu0, zero_add, Submodule.Quotient.mk_eq_zero]
    exact N.smul_mem r hv
  obtain ⟨S, hSt, hS_le⟩ :=
    exists_le_of_finset_iInf_le t (fun S ↦ Module.annihilator R S) hprime hinf_le
  have hSs : S ∈ s := (Finset.mem_filter.mp hSt).1
  have hnSN : ¬ (S ≤ N) := (Finset.mem_filter.mp hSt).2
  refine ⟨S, hSs, le_antisymm ?_ ?_⟩
  · have hrad_le := Ideal.radical_mono hS_le; rwa [hprime.radical] at hrad_le
  · let φ : S →ₗ[R] M ⧸ N := N.mkQ ∘ₗ S.subtype
    have hker_lt : LinearMap.ker φ < ⊤ := by
      refine lt_of_le_of_ne le_top fun hker ↦ hnSN fun x hx ↦ ?_
      exact (Submodule.Quotient.mk_eq_zero N).mp (hker ▸ Submodule.mem_top : (⟨x, hx⟩ : S) ∈ _)
    have hR_psec : IsPSecondary (Module.annihilator R S).radical (LinearMap.range φ) :=
      (LinearMap.quotKerEquivRange φ).isPSecondary_iff.mp
        ((hsec S hSs).isPSecondary_radical_annihilator.quotient hker_lt)
    have hrad_le := Ideal.radical_mono
      ((LinearMap.range φ).subtype.annihilator_le_of_injective Subtype.val_injective)
    rwa [hprime.radical, hR_psec.radical_annihilator] at hrad_le

/-- **First Uniqueness Theorem for Secondary Representations**: over a Noetherian ring $R$, if
$M = \sum_{S \in s} S$ is a minimal secondary decomposition of $M$, then
$\mathrm{Att}_R(M) = \{\sqrt{\mathrm{Ann}_R(S)} \mid S \in s\}$. -/
theorem attachedPrimes_eq_image_of_isMinimalSecondary [IsNoetherianRing R]
    {s : Finset (Submodule R M)} (hsec : ∀ S ∈ s, IsSecondary R S) (htop : s.sup id = ⊤)
    (hmin : ∀ S ∈ s, ¬ (S ≤ (s.erase S).sup id)) :
    attachedPrimes R M =
      (fun S : Submodule R M ↦ (Module.annihilator R S).radical) '' (s : Set (Submodule R M)) := by
  refine (attachedPrimes_subset_image_of_isSecondary hsec htop).antisymm ?_
  rintro p ⟨S, hSs, rfl⟩
  let T : Submodule R M := (s.erase S).sup id
  have hMT_psec : IsPSecondary (Module.annihilator R S).radical (M ⧸ T) :=
    isPSecondary_quotient_erase_sup hsec htop hmin hSs
  exact attachedPrimes_surjective_subset T.mkQ (Submodule.mkQ_surjective T)
    hMT_psec.mem_attachedPrimes

end Module

end Decomposition

/-! ### Artinian modules over Noetherian rings and finite length -/

namespace IsArtinian

section Quotients

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every attached prime $\mathfrak{p}$ of an Artinian module $M$ is realized by a
$\mathfrak{p}$-secondary quotient $M / K$. -/
theorem exists_quotient_isPSecondary_of_mem_attachedPrimes [IsArtinian R M]
    {p : Ideal R} (hp : p ∈ Module.attachedPrimes R M) :
    ∃ K : Submodule R M, Module.IsPSecondary p (M ⧸ K) := by
  obtain ⟨s, hsec, htop, hmin⟩ := exists_minimal_secondary_decomposition (R := R) (M := M)
  obtain ⟨S, hSs, rfl⟩ := Module.attachedPrimes_subset_image_of_isSecondary hsec htop hp
  exact ⟨(s.erase S).sup id, isPSecondary_quotient_erase_sup hsec htop hmin hSs⟩

end Quotients

section NoetherianRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherianRing R]

/-- An Artinian module over a Noetherian ring has only finitely many attached primes. -/
theorem finite_attachedPrimes [IsArtinian R M] : (Module.attachedPrimes R M).Finite := by
  obtain ⟨s, hsec, htop, hmin⟩ := exists_minimal_secondary_decomposition (R := R) (M := M)
  rw [Module.attachedPrimes_eq_image_of_isMinimalSecondary hsec htop hmin]
  exact s.finite_toSet.image _

/-- An Artinian module over a Noetherian ring has a finite attached prime spectrum. -/
theorem finite_attachedPrimeSpectrum [IsArtinian R M] :
    (Module.attachedPrimeSpectrum R M).Finite := by
  have hset : Module.attachedPrimeSpectrum R M =
      PrimeSpectrum.asIdeal ⁻¹' Module.attachedPrimes R M := by ext p; simp
  rw [hset]
  exact (finite_attachedPrimes (R := R) (M := M)).preimage fun _ _ _ _ h ↦ PrimeSpectrum.ext h

/-- A nontrivial Artinian module over a Noetherian ring has at least one attached prime. -/
theorem nonempty_attachedPrimes_of_nontrivial [IsArtinian R M] [Nontrivial M] :
    (Module.attachedPrimes R M).Nonempty := by
  obtain ⟨s, hsec, htop, hmin⟩ := exists_minimal_secondary_decomposition (R := R) (M := M)
  have hs_ne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sup_empty] at htop
    exact bot_ne_top htop
  obtain ⟨S, hSs⟩ := hs_ne
  rw [Module.attachedPrimes_eq_image_of_isMinimalSecondary hsec htop hmin]
  exact ⟨(Module.annihilator R S).radical, S, hSs, rfl⟩

/-- An Artinian module over a Noetherian ring has empty attached primes if and only if it is a
subsingleton. -/
theorem attachedPrimes_eq_empty_iff [IsArtinian R M] :
    Module.attachedPrimes R M = ∅ ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.attachedPrimes_subsingleton⟩
  by_contra hns
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hns
  exact (nonempty_attachedPrimes_of_nontrivial (R := R) (M := M)).ne_empty h

/-- For an Artinian module $M$ over a Noetherian ring $R$, the radical of $\mathrm{Ann}_R(M)$
equals the intersection of all attached primes of $M$. -/
theorem radical_annihilator_eq_iInf_attachedPrimes [IsArtinian R M] :
    (Module.annihilator R M).radical = ⨅ p ∈ Module.attachedPrimes R M, p := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun p hp ↦ ?_
    rw [Module.mem_attachedPrimes_iff, Module.isAttachedPrime_def] at hp
    obtain ⟨hprime, N, rfl⟩ := hp
    calc (Module.annihilator R M).radical ≤ (Module.annihilator R (M ⧸ N)).radical :=
        Ideal.radical_mono (N.mkQ.annihilator_le_of_surjective (Submodule.mkQ_surjective N))
      _ = Module.annihilator R (M ⧸ N) := hprime.radical
  · obtain ⟨s, hsec, htop, hmin⟩ := exists_minimal_secondary_decomposition (R := R) (M := M)
    have himg := Module.attachedPrimes_eq_image_of_isMinimalSecondary hsec htop hmin
    intro r hr
    have hpow_ex : ∀ S : s, ∃ n : ℕ, r ^ n ∈ Module.annihilator R (S : Submodule R M) := by
      rintro ⟨S, hSs⟩
      exact Ideal.mem_radical_iff.mp ((Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp hr) _))
        (himg ▸ Set.mem_image_of_mem _ hSs))
    choose n hn using hpow_ex
    refine ⟨∑ S : s, n S, Module.mem_annihilator.mpr fun m ↦ ?_⟩
    refine Finset.sup_induction (s := s) (f := id)
      (p := fun K : Submodule R M ↦ ∀ x ∈ K, (r ^ ∑ S : s, n S) • x = 0)
      (fun x hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx, smul_zero])
      (fun K₁ hK₁ K₂ hK₂ x hx ↦ ?_) (fun S hSs x hx ↦ ?_) m (htop ▸ Submodule.mem_top)
    · obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add, hK₁ x₁ hx₁, hK₂ x₂ hx₂, add_zero]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        (Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨S, hSs⟩))
      have hzero : r ^ n ⟨S, hSs⟩ • x = 0 :=
        congrArg Subtype.val (Module.mem_annihilator.mp (hn ⟨S, hSs⟩) ⟨x, hx⟩)
      rw [hd, pow_add, mul_comm, mul_smul, hzero, smul_zero]

/-- For an Artinian module $M$ over a Noetherian ring $R$, some power of
$\bigcap_{\mathfrak{p} \in \mathrm{Att}_R(M)} \mathfrak{p}$ annihilates $M$. -/
theorem exists_pow_iInf_attachedPrimes_le_annihilator [IsArtinian R M] :
    ∃ k : ℕ, (⨅ p ∈ Module.attachedPrimes R M, p) ^ k ≤ Module.annihilator R M :=
  Ideal.exists_pow_le_of_le_radical_of_fg
    (radical_annihilator_eq_iInf_attachedPrimes (R := R) (M := M)).ge (IsNoetherian.noetherian _)

omit [IsNoetherianRing R] in
/-- Helper: an Artinian $R$-module annihilated by a maximal ideal $q$ of $R$ is Noetherian. -/
private lemma isNoetherian_of_isArtinian_of_isMaximal_le_annihilator
    {Q : Type*} [AddCommGroup Q] [Module R Q] [IsArtinian R Q] {q : Ideal R}
    (hq : q.IsMaximal) (hqQ : q ≤ Module.annihilator R Q) : IsNoetherian R Q := by
  let _ : Field (R ⧸ q) := Ideal.Quotient.field q
  let _ : SMul (R ⧸ q) Q :=
    { smul := fun r x ↦ Quotient.liftOn' r (· • x) fun a b hab ↦ by
        rw [← sub_eq_zero, ← sub_smul]
        exact Module.mem_annihilator.mp (hqQ (Ideal.Quotient.eq.mp (Quotient.sound hab))) x }
  have hsmul_mk : ∀ (a : R) (x : Q), (Ideal.Quotient.mk q a) • x = a • x := fun _ _ ↦ rfl
  let _ : Module (R ⧸ q) Q :=
    { one_smul := one_smul R, zero_smul := zero_smul R
      mul_smul := fun r s x ↦ Quotient.inductionOn₂' r s fun a b ↦ by
        change (Ideal.Quotient.mk q (a * b)) • x =
          (Ideal.Quotient.mk q a) • ((Ideal.Quotient.mk q b) • x)
        rw [hsmul_mk, hsmul_mk, hsmul_mk, mul_smul]
      smul_zero := fun r ↦ Quotient.inductionOn' r fun a ↦ smul_zero a
      smul_add := fun r x y ↦ Quotient.inductionOn' r fun a ↦ smul_add a x y
      add_smul := fun r s x ↦ Quotient.inductionOn₂' r s fun a b ↦ by
        change (Ideal.Quotient.mk q (a + b)) • x =
          (Ideal.Quotient.mk q a) • x + (Ideal.Quotient.mk q b) • x
        rw [hsmul_mk, hsmul_mk, hsmul_mk, add_smul] }
  let l : Q →ₛₗ[Ideal.Quotient.mk q] Q :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hArtQ : IsArtinian (R ⧸ q) Q :=
    (LinearMap.isArtinian_iff_of_bijective l Function.bijective_id).mp inferInstance
  have hNoethQ : IsNoetherian (R ⧸ q) Q :=
    (IsSemisimpleModule.finite_tfae (R := R ⧸ q) (M := Q)).out 3 2 |>.mp hArtQ
  refine ⟨fun K ↦ ?_⟩
  let K' : Submodule (R ⧸ q) Q :=
    { toAddSubmonoid := K.toAddSubmonoid
      smul_mem' := fun r x hx ↦ Quotient.inductionOn' r (fun a ↦ K.smul_mem a hx) }
  obtain ⟨s, hs⟩ := hNoethQ.noetherian K'
  refine ⟨s, le_antisymm (Submodule.span_le.mpr fun y hy ↦ (hs ▸ Submodule.subset_span hy : y ∈ K'))
    fun x hx ↦ ?_⟩
  have hxK' : x ∈ K' := hx
  rw [← hs] at hxK'
  refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span R (s : Set Q))
    (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ (Submodule.span R (s : Set Q)).add_mem ha hb) (fun c y _ hy ↦ ?_) hxK'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [hsmul_mk]
  exact Submodule.smul_mem _ a hy

omit [IsNoetherianRing R] in
/-- Helper: if an Artinian $R$-module is annihilated by a product of maximal ideals, it is
Noetherian. -/
private lemma isNoetherian_of_isArtinian_of_list_prod_le
    {Q : Type*} [AddCommGroup Q] [Module R Q] [IsArtinian R Q] (L : List (Ideal R))
    (hmax : ∀ q ∈ L, q.IsMaximal) (hprod : L.prod ≤ Module.annihilator R Q) :
    IsNoetherian R Q := by
  induction L generalizing Q with
  | nil =>
    rw [List.prod_nil, Ideal.one_eq_top, top_le_iff, Module.annihilator_eq_top_iff] at hprod
    infer_instance
  | cons q L' ih =>
    rw [List.prod_cons] at hprod
    let Q' : Submodule R Q := q • (⊤ : Submodule R Q)
    have hQ'_noeth : IsNoetherian R Q' := by
      refine ih (Q := Q') (fun r hr ↦ hmax r (List.mem_cons_of_mem q hr))
        fun {a} ha ↦ Module.mem_annihilator.mpr fun ⟨x, hx⟩ ↦ ?_
      have hax : a • x ∈ (q * L'.prod) • (⊤ : Submodule R Q) := by
        rw [mul_comm, Submodule.mul_smul]; exact Submodule.smul_mem_smul ha hx
      have hbot : (q * L'.prod) • (⊤ : Submodule R Q) = ⊥ := by
        rw [eq_bot_iff, Submodule.smul_le]
        exact fun r hr y _ ↦ Module.mem_annihilator.mp (hprod hr) y
      rw [hbot, Submodule.mem_bot] at hax
      exact Subtype.ext hax
    have hquot_noeth : IsNoetherian R (Q ⧸ Q') := by
      refine isNoetherian_of_isArtinian_of_isMaximal_le_annihilator (hmax q List.mem_cons_self)
        fun r hr ↦ Module.mem_annihilator.mpr fun y ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Q' y
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    exact (isNoetherian_iff_submodule_quotient Q').mpr ⟨hQ'_noeth, hquot_noeth⟩

/-- **Finite Length Characterization for Artinian Modules**: for an Artinian module $N$ over a
commutative Noetherian ring $R$, the following are equivalent:
1. $N$ has finite length over $R$ (`IsFiniteLength R N`);
2. every prime in $\mathrm{Cosupp}_R(N)$ is maximal;
3. every prime in $\mathrm{Att}_R(N)$ is maximal. -/
theorem isFiniteLength_tfae {N : Type*} [AddCommGroup N] [Module R N] [IsArtinian R N] :
    List.TFAE [
      IsFiniteLength R N,
      Module.cosupport R N ⊆ {p | p.asIdeal.IsMaximal},
      Module.attachedPrimeSpectrum R N ⊆ {p | p.asIdeal.IsMaximal}
    ] := by
  tfae_have 1 → 2 := by
    intro hfl p hp
    rw [Module.mem_cosupport_iff] at hp
    obtain ⟨hnoeth, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfl
    have : IsNoetherian R N := hnoeth
    obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R N)
    let φ : R →ₗ[R] (↥s → N) :=
      { toFun := fun r x ↦ r • x.1
        map_add' := fun a b ↦ funext fun x ↦ add_smul a b x.1
        map_smul' := fun a r ↦ funext fun x ↦ mul_smul a r x.1 }
    have hker : LinearMap.ker φ = Module.annihilator R N := by
      ext r
      rw [LinearMap.mem_ker, Module.mem_annihilator, funext_iff, Subtype.forall]
      refine ⟨fun h n ↦ ?_, fun h x _ ↦ h x⟩
      refine Submodule.span_induction (p := fun n _ ↦ r • n = 0) (fun y hy ↦ h y hy) (smul_zero r)
        (fun a b _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [smul_comm, ha, smul_zero]) (hs ▸ Submodule.mem_top)
    have : IsArtinian R (R ⧸ LinearMap.ker φ) :=
      isArtinian_of_injective _ φ.quotKerEquivRange.injective
    have : IsArtinian R (R ⧸ Module.annihilator R N) :=
      isArtinian_of_linearEquiv (Submodule.quotEquivOfEq _ _ hker)
    have : IsArtinianRing (R ⧸ Module.annihilator R N) := isArtinian_of_tower R ‹_›
    let P : Ideal (R ⧸ Module.annihilator R N) :=
      p.asIdeal.map (Ideal.Quotient.mk (Module.annihilator R N))
    have : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by simpa [Ideal.mk_ker] using hp)
    have : P.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P
    let g : R →+* (R ⧸ Module.annihilator R N) ⧸ P :=
      (Ideal.Quotient.mk P).comp (Ideal.Quotient.mk (Module.annihilator R N))
    have hg_surj : Function.Surjective g :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hg_ker : RingHom.ker g = p.asIdeal := by
      have hcomap : P.comap (Ideal.Quotient.mk (Module.annihilator R N)) = p.asIdeal := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]; exact sup_of_le_left hp
      rw [← hcomap]; ext x; simp [g, Ideal.Quotient.eq_zero_iff_mem]
    let _ : Field ((R ⧸ Module.annihilator R N) ⧸ P) := Ideal.Quotient.field P
    exact Ideal.Quotient.maximal_of_isField _
      (((Ideal.quotEquivOfEq hg_ker).symm.trans
        (RingHom.quotientKerEquivOfSurjective hg_surj)).toMulEquiv.isField (Field.toIsField _))
  tfae_have 2 → 3 := fun hcos ↦ Module.attachedPrimeSpectrum_subset_cosupport.trans hcos
  tfae_have 3 → 1 := by
    intro hatt
    rw [isFiniteLength_iff_isNoetherian_isArtinian]
    refine ⟨?_, inferInstance⟩
    obtain ⟨k, hk⟩ := exists_pow_iInf_attachedPrimes_le_annihilator (R := R) (M := N)
    obtain ⟨t, ht⟩ := (finite_attachedPrimes (R := R) (M := N)).exists_finset_coe
    have hprod_inf : (∏ q ∈ t, q) ≤ ⨅ q ∈ Module.attachedPrimes R N, q :=
      le_iInf₂ fun q hq ↦ Ideal.prod_le_inf.trans (Finset.inf_le ((Finset.mem_coe.symm.trans
        (Set.ext_iff.mp ht q)).mpr hq))
    let L : List (Ideal R) := (List.replicate k t.toList).flatten
    have hL_max : ∀ q ∈ L, q.IsMaximal := fun q hq ↦ by
      obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
      have hq_att : q ∈ Module.attachedPrimes R N := (Finset.mem_coe.symm.trans
        (Set.ext_iff.mp ht q)).mp (Finset.mem_toList.mp ((List.mem_replicate.mp hl).2 ▸ hql))
      exact @hatt ⟨q, (Module.mem_attachedPrimes_iff.mp hq_att).isPrime⟩
        (Module.mem_attachedPrimeSpectrum_iff.mpr hq_att)
    have hL_prod : L.prod ≤ Module.annihilator R N := by
      rw [List.prod_flatten, List.map_replicate, List.prod_replicate, Finset.prod_toList]
      exact (Ideal.pow_right_mono hprod_inf k).trans hk
    exact isNoetherian_of_isArtinian_of_list_prod_le L hL_max hL_prod
  tfae_finish

/-- An Artinian module over a Noetherian ring has finite length if and only if every prime in its
cosupport is maximal. -/
theorem isFiniteLength_iff_cosupport_subset_maximal {N : Type*} [AddCommGroup N] [Module R N]
    [IsArtinian R N] :
    IsFiniteLength R N ↔ Module.cosupport R N ⊆ {p | p.asIdeal.IsMaximal} :=
  (isFiniteLength_tfae (R := R) (N := N)).out 1 2

/-- An Artinian module over a Noetherian ring has finite length if and only if every prime in its
attached prime spectrum is maximal. -/
theorem isFiniteLength_iff_attachedPrimeSpectrum_subset_maximal {N : Type*} [AddCommGroup N]
    [Module R N] [IsArtinian R N] :
    IsFiniteLength R N ↔ Module.attachedPrimeSpectrum R N ⊆ {p | p.asIdeal.IsMaximal} :=
  (isFiniteLength_tfae (R := R) (N := N)).out 1 3

/-- For an Artinian module over a Noetherian ring, every prime in the cosupport is maximal if and
only if every prime in the attached prime spectrum is maximal. -/
theorem cosupport_subset_maximal_iff_attachedPrimeSpectrum_subset_maximal {N : Type*}
    [AddCommGroup N] [Module R N] [IsArtinian R N] :
    Module.cosupport R N ⊆ {p | p.asIdeal.IsMaximal} ↔
      Module.attachedPrimeSpectrum R N ⊆ {p | p.asIdeal.IsMaximal} :=
  (isFiniteLength_tfae (R := R) (N := N)).out 2 3

end NoetherianRing

end IsArtinian
