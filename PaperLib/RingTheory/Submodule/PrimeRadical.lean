module

public import PaperLib.RingTheory.Submodule.Multiplication
public import Mathlib.Algebra.Field.Rat

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Int.Basic
import PaperLib.Algebra.Semimodule.Extraordinary

/-!
# Prime Radical Lattice Identities, Transfer Laws, and Multiplication Colon Formulas

Building on `Submodule.primeRadical` and `Module.IsMultiplication` in
`PaperLib.RingTheory.Submodule.Multiplication`, this module establishes the full lattice,
transfer, and colon-ideal theory of the prime radical $\mathrm{rad}_M(N)$:

- `⊤`-criteria (`Submodule.primeRadical_eq_top_iff`, `Submodule.primeRadical_ne_top_iff`),
  semiprimality whenever `N.primeRadical ≠ ⊤` (`Submodule.isSemiprime_primeRadical_of_ne_top`),
  coincidence with `Ideal.radical` when $M = R$ (`Submodule.primeRadical_ideal_eq_radical`), and
  the radical inclusion for singleton colon ideals
  (`Submodule.radical_colon_singleton_le_colon_singleton_primeRadical`).
- Pullback and pushforward laws along arbitrary linear maps (`Submodule.IsPrime.comap_of_ne_top`),
  linear equivalences, surjective linear maps, quotients, binary direct products
  (`Submodule.primeRadical_prod`), prime-avoiding scalar residuals, and module localizations
  (`Submodule.localized'_primeRadical_le`).
- Multiplication-module extensions: the `· • ⊤ ⊣ ·.colon Set.univ` adjunction, distribution of
  `Submodule.primeRadical` over binary and nonempty finite intersections
  (`Submodule.primeRadical_inf`, `Submodule.primeRadical_inf'`), the singleton-colon radical formula
  `Submodule.colon_singleton_primeRadical`, and exact ideal-action cancellation in finitely
  generated faithful multiplication modules.
- Concrete $\mathbb{Z}$-witnesses on the divisible torsion quotient $\mathbb{Q} / \mathbb{Z}$
  showing that `⊥ ≠ ⊤` while `⊥.primeRadical = ⊤`.

## Main declarations

- `Submodule.primeRadical_eq_top_iff`, `Submodule.primeRadical_ne_top_iff`,
  `Submodule.isSemiprime_primeRadical_of_ne_top`, `Submodule.primeRadical_ideal_eq_radical`,
  `Submodule.radical_colon_singleton_le_colon_singleton_primeRadical`.
- `Submodule.IsPrime.comap_of_ne_top`, `Submodule.primeRadical_comap_equiv`,
  `Submodule.primeRadical_map_equiv`, `Submodule.comap_lsmul_primeRadical_eq`,
  `Submodule.primeRadical_comap_lsmul_eq`, `Submodule.primeRadical_prod`,
  `Submodule.primeRadical_comap_of_surjective`,
  `Submodule.primeRadical_map_of_surjective_of_ker_le`, `Submodule.primeRadical_comap_mkQ`,
  `Submodule.primeRadical_map_mkQ`, `Submodule.localized'_primeRadical_le`.
- `Submodule.smul_top_le_iff_le_colon_univ`, `Submodule.le_colon_univ_ideal_smul_top`,
  `Submodule.IsPrime.inf_le`, `Submodule.primeRadical_inf`, `Submodule.primeRadical_inf'`,
  `Submodule.colon_singleton_primeRadical`, `Submodule.ideal_smul_top_le_ideal_smul_top_iff`,
  `Submodule.ideal_smul_top_eq_ideal_smul_top_iff`.
- `Submodule.bot_quotient_rat_int_ne_top`, `Submodule.primeRadical_bot_quotient_rat_int`.
-/

public section

namespace Submodule

/-! ### Semiprimality, colon-radical inclusion, and linear-map transfer -/

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The prime radical `N.primeRadical` equals `⊤` if and only if no prime submodule of $M$
contains $N$. -/
theorem primeRadical_eq_top_iff {N : Submodule R M} :
    N.primeRadical = ⊤ ↔ ∀ P : Submodule R M, N ≤ P → ¬ P.IsPrime := by
  refine ⟨fun h P hNP hP ↦ hP.ne_top (top_unique (h ▸ primeRadical_le_of_isPrime hNP hP)),
    fun h ↦ eq_top_iff'.mpr fun x ↦ mem_primeRadical_iff.mpr fun P hNP hP ↦ (h P hNP hP).elim⟩

/-- The prime radical `N.primeRadical` is proper if and only if $N$ is contained in at least one
prime submodule of $M$. -/
theorem primeRadical_ne_top_iff {N : Submodule R M} :
    N.primeRadical ≠ ⊤ ↔ ∃ P : Submodule R M, P.IsPrime ∧ N ≤ P := by
  rw [ne_eq, primeRadical_eq_top_iff]
  push Not
  exact exists_congr fun _ ↦ and_comm

/-- Whenever `N.primeRadical` is proper, it is a semiprime submodule of $M$. -/
theorem isSemiprime_primeRadical_of_ne_top {N : Submodule R M} (h : N.primeRadical ≠ ⊤) :
    N.primeRadical.IsSemiprime :=
  ⟨h, fun {_ _} hrx ↦ mem_primeRadical_iff.mpr fun P hNP hP ↦
    hP.isSemiprime.smul_mem_of_sq_smul_mem (mem_primeRadical_iff.mp hrx P hNP hP)⟩

/-- Viewing an ideal $I$ of a commutative semiring $R$ as an $R$-submodule of $R$, its submodule
prime radical coincides with `Ideal.radical I`. -/
theorem primeRadical_ideal_eq_radical (I : Ideal R) :
    (I : Submodule R R).primeRadical = I.radical := by
  ext x
  rw [mem_primeRadical_iff, Ideal.radical_eq_sInf, Submodule.mem_sInf]
  exact ⟨fun h J ⟨hIJ, hJ⟩ ↦ h J hIJ (isPrime_iff_idealIsPrime.mpr hJ),
    fun h P hIP hP ↦ h P ⟨hIP, isPrime_iff_idealIsPrime.mp hP⟩⟩

/-- The ideal radical of the singleton colon `(N :_R {m})` is contained in the singleton colon
`(N.primeRadical :_R {m})`. -/
theorem radical_colon_singleton_le_colon_singleton_primeRadical (N : Submodule R M) (m : M) :
    (N.colon {m}).radical ≤ N.primeRadical.colon {m} := by
  rintro r ⟨n, hrn⟩
  rw [mem_colon_singleton] at hrn ⊢
  rw [mem_primeRadical_iff]
  intro P hNP hP
  have hmem : (r ^ n) • m ∈ P := hNP hrn
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, one_smul] at hmem
    exact P.smul_mem r hmem
  · exact hP.isSemiprime.smul_mem_of_pow_smul_mem hn hmem

/-- Pulling back a prime submodule $P' \le M'$ along any $R$-linear map $f : M \to_R M'$ yields a
prime submodule of $M$ whenever the preimage `P'.comap f` is proper. -/
theorem IsPrime.comap_of_ne_top {M' : Type*} [AddCommMonoid M'] [Module R M']
    {f : M →ₗ[R] M'} {P' : Submodule R M'} (hP' : P'.IsPrime) (hne : P'.comap f ≠ ⊤) :
    (P'.comap f).IsPrime := by
  refine ⟨hne, fun {r x} hrx ↦ ?_⟩
  rw [mem_comap, map_smul] at hrx
  refine (hP'.mem_or_mem hrx).imp (fun hx ↦ hx) fun hr ↦ ?_
  rw [mem_colon_univ_iff] at hr ⊢
  intro y
  rw [mem_comap, map_smul]
  exact hr (f y)

/-- Pulling back a submodule along an $R$-linear equivalence commutes with
`Submodule.primeRadical`. -/
@[simp]
theorem primeRadical_comap_equiv {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') (K : Submodule R M') :
    (K.comap e.toLinearMap).primeRadical = K.primeRadical.comap e.toLinearMap := by
  ext x
  simp only [mem_primeRadical_iff, mem_comap, LinearEquiv.coe_coe]
  refine ⟨fun h P' hKP' hP' ↦ ?_, fun h P hKP hP ↦ ?_⟩
  · exact h (P'.comap e.toLinearMap) (comap_mono hKP') ((isPrime_comap_equiv_iff e).mpr hP')
  · have hPmap : (P.map e.toLinearMap).IsPrime := (isPrime_map_equiv_iff e).mpr hP
    have hKmap : K ≤ P.map e.toLinearMap := by
      rw [← map_comap_eq_of_surjective e.surjective K]
      exact map_mono hKP
    have hx : x ∈ (P.map e.toLinearMap).comap e.toLinearMap := h (P.map e.toLinearMap) hKmap hPmap
    rwa [comap_map_eq_of_injective e.injective] at hx

/-- Pushing forward a submodule along an $R$-linear equivalence commutes with
`Submodule.primeRadical`. -/
@[simp]
theorem primeRadical_map_equiv {M' : Type*} [AddCommMonoid M'] [Module R M']
    (e : M ≃ₗ[R] M') (N : Submodule R M) :
    (N.map e.toLinearMap).primeRadical = N.primeRadical.map e.toLinearMap := by
  apply comap_injective_of_surjective e.surjective
  rw [← primeRadical_comap_equiv e, comap_map_eq_of_injective e.injective,
    comap_map_eq_of_injective e.injective]

/-! ### Prime-avoiding scalar colons -/

/-- If $s \in R$ avoids $(P :_R M)$ for every prime submodule $P$ containing $N$, then taking the
scalar preimage `(· :_M s)` of `N.primeRadical` recovers `N.primeRadical`. -/
theorem comap_lsmul_primeRadical_eq {N : Submodule R M} {s : R}
    (hs : ∀ P : Submodule R M, P.IsPrime → N ≤ P → s ∉ P.colon Set.univ) :
    N.primeRadical.comap (LinearMap.lsmul R M s) = N.primeRadical := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ N.primeRadical.smul_mem s hx)
  rw [mem_comap, LinearMap.lsmul_apply] at hx
  exact mem_primeRadical_iff.mpr fun P hNP hP ↦
    hP.mem_of_smul_mem (mem_primeRadical_iff.mp hx P hNP hP) (hs P hP hNP)

/-- If $s \in R$ avoids $(P :_R M)$ for every prime submodule $P$ containing $N$, then the prime
radical of the scalar preimage `N.comap (LinearMap.lsmul R M s)` equals `N.primeRadical`. -/
theorem primeRadical_comap_lsmul_eq {N : Submodule R M} {s : R}
    (hs : ∀ P : Submodule R M, P.IsPrime → N ≤ P → s ∉ P.colon Set.univ) :
    (N.comap (LinearMap.lsmul R M s)).primeRadical = N.primeRadical := by
  refine le_antisymm ?_ (primeRadical_mono fun x hx ↦ N.smul_mem s hx)
  refine le_sInf fun P ⟨hNP, hP⟩ ↦ primeRadical_le_of_isPrime (fun x hx ↦ ?_) hP
  rw [mem_comap, LinearMap.lsmul_apply] at hx
  exact hP.mem_of_smul_mem (hNP hx) (hs P hP hNP)

end CommSemiring

/-! ### Direct products -/

section ProdCommSemiring

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]

/-- The prime radical of a binary product submodule $N_1 \times N_2 \le M_1 \times M_2$ equals the
product of the component prime radicals. -/
@[simp]
theorem primeRadical_prod (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    (N₁.prod N₂).primeRadical = N₁.primeRadical.prod N₂.primeRadical := by
  refine le_antisymm ?_ ?_
  · rintro ⟨x₁, x₂⟩ hx
    rw [mem_prod]
    refine ⟨mem_primeRadical_iff.mpr fun P₁ hN₁P₁ hP₁ ↦ ?_,
      mem_primeRadical_iff.mpr fun P₂ hN₂P₂ hP₂ ↦ ?_⟩
    · exact (mem_primeRadical_iff.mp hx (P₁.prod ⊤)
        (prod_mono hN₁P₁ le_top) (isPrime_prod_left_top_iff.mpr hP₁)).1
    · exact (mem_primeRadical_iff.mp hx ((⊤ : Submodule R M₁).prod P₂)
        (prod_mono le_top hN₂P₂) (isPrime_prod_top_right_iff.mpr hP₂)).2
  · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    rw [mem_primeRadical_iff]
    intro P hNP hP
    have h₁ : (x₁, (0 : M₂)) ∈ P := by
      let P₁ : Submodule R M₁ := P.comap (LinearMap.inl R M₁ M₂)
      by_cases htop₁ : P₁ = ⊤
      · have hx₁_mem : x₁ ∈ P₁ := htop₁.symm ▸ mem_top
        exact hx₁_mem
      · have hP₁ : P₁.IsPrime := hP.comap_of_ne_top htop₁
        have hN₁ : N₁ ≤ P₁ := fun y₁ hy₁ ↦ hNP ⟨hy₁, N₂.zero_mem⟩
        exact mem_primeRadical_iff.mp hx₁ P₁ hN₁ hP₁
    have h₂ : ((0 : M₁), x₂) ∈ P := by
      let P₂ : Submodule R M₂ := P.comap (LinearMap.inr R M₁ M₂)
      by_cases htop₂ : P₂ = ⊤
      · have hx₂_mem : x₂ ∈ P₂ := htop₂.symm ▸ mem_top
        exact hx₂_mem
      · have hP₂ : P₂.IsPrime := hP.comap_of_ne_top htop₂
        have hN₂ : N₂ ≤ P₂ := fun y₂ hy₂ ↦ hNP ⟨N₁.zero_mem, hy₂⟩
        exact mem_primeRadical_iff.mp hx₂ P₂ hN₂ hP₂
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using P.add_mem h₁ h₂

end ProdCommSemiring

/-! ### Surjective linear maps and quotients -/

section SurjectiveCommRing

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R M']

/-- Pulling back a submodule $K \le M'$ along a surjective $R$-linear map $f : M \to_R M'$ commutes
with `Submodule.primeRadical`. -/
theorem primeRadical_comap_of_surjective {f : M →ₗ[R] M'} (hf : Function.Surjective f)
    (K : Submodule R M') :
    (K.comap f).primeRadical = K.primeRadical.comap f := by
  ext x
  simp only [mem_primeRadical_iff, mem_comap]
  refine ⟨fun h P' hKP' hP' ↦ ?_, fun h P hKP hP ↦ ?_⟩
  · exact h (P'.comap f) (comap_mono hKP') ((isPrime_comap_iff_of_surjective hf).mpr hP')
  · have hker : LinearMap.ker f ≤ P :=
      (comap_mono (bot_le : (⊥ : Submodule R M') ≤ K)).trans hKP
    have hcomap : (P.map f).comap f = P := by
      rw [comap_map_eq, sup_eq_left.mpr hker]
    have hPmap : (P.map f).IsPrime :=
      (isPrime_comap_iff_of_surjective hf).mp (hcomap.symm ▸ hP)
    have hKmap : K ≤ P.map f := by
      rw [← map_comap_eq_of_surjective hf K]
      exact map_mono hKP
    have hfx : f x ∈ P.map f := h (P.map f) hKmap hPmap
    exact hcomap ▸ hfx

/-- Pushing forward a submodule $N \le M$ containing $\ker f$ along a surjective $R$-linear map
$f : M \to_R M'$ commutes with `Submodule.primeRadical`. -/
theorem primeRadical_map_of_surjective_of_ker_le {f : M →ₗ[R] M'} (hf : Function.Surjective f)
    {N : Submodule R M} (hker : LinearMap.ker f ≤ N) :
    N.primeRadical.map f = (N.map f).primeRadical := by
  have hcomap : (N.map f).comap f = N := by
    rw [comap_map_eq, sup_eq_left.mpr hker]
  calc
    N.primeRadical.map f = ((N.map f).comap f).primeRadical.map f := by rw [hcomap]
    _ = ((N.map f).primeRadical.comap f).map f := by
      rw [primeRadical_comap_of_surjective hf]
    _ = (N.map f).primeRadical := map_comap_eq_of_surjective hf _

/-- Pulling back a submodule of $M / K$ along `Submodule.mkQ` commutes with
`Submodule.primeRadical`. -/
@[simp]
theorem primeRadical_comap_mkQ (K : Submodule R M) (P : Submodule R (M ⧸ K)) :
    (P.comap K.mkQ).primeRadical = P.primeRadical.comap K.mkQ :=
  primeRadical_comap_of_surjective (mkQ_surjective K) P

/-- For submodules $K \le N \le M$, the prime radical of the quotient image `N.map K.mkQ` in
$M / K$ equals `(N.primeRadical).map K.mkQ`. -/
theorem primeRadical_map_mkQ {K N : Submodule R M} (hKN : K ≤ N) :
    (N.map K.mkQ).primeRadical = N.primeRadical.map K.mkQ :=
  (primeRadical_map_of_surjective_of_ker_le (mkQ_surjective K) ((ker_mkQ K).trans_le hKN)).symm

end SurjectiveCommRing

/-! ### Localization inclusion -/

section Localization

variable {R S M M' : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [AddCommMonoid M']
  [Module R M] [Module R M'] [Algebra R S] [Module S M'] [IsScalarTower R S M'] {U : Submonoid R}
  [IsLocalization U S] {f : M →ₗ[R] M'} [IsLocalizedModule U f]

/-- Localizing `N.primeRadical` along a module localization map $f : M \to_R M'$ at $U$ is
contained in the prime radical of `N.localized' S U f`. -/
theorem localized'_primeRadical_le (N : Submodule R M) :
    N.primeRadical.localized' S U f ≤ (N.localized' S U f).primeRadical := by
  rw [(localized'gi S U f).gc.le_iff_le]
  intro x hx
  rw [mem_comap, restrictScalars_mem, mem_primeRadical_iff]
  intro P' hNP' hP'
  have hP : ((P'.restrictScalars R).comap f).IsPrime := hP'.comap_restrictScalars U f
  have hNP : N ≤ (P'.restrictScalars R).comap f := (localized'gi S U f).gc.le_iff_le.mp hNP'
  exact mem_primeRadical_iff.mp hx ((P'.restrictScalars R).comap f) hNP hP

end Localization

/-! ### Multiplication-module adjunction, intersections, singleton colons, and cancellation -/

section MultiplicationAdjunction

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Galois adjunction between `· • ⊤` and `·.colon Set.univ`: $I \cdot \top \le N$ if and only if
$I \le (N :_R M)$. -/
theorem smul_top_le_iff_le_colon_univ {I : Ideal R} {N : Submodule R M} :
    I • (⊤ : Submodule R M) ≤ N ↔ I ≤ N.colon Set.univ := by
  rw [smul_le]
  refine ⟨fun h r hr ↦ mem_colon_univ_iff.mpr fun x ↦ h r hr x mem_top,
    fun h r hr x _ ↦ mem_colon_univ_iff.mp (h hr) x⟩

/-- For every ideal $I$ of $R$, one has $I \le (I \cdot \top :_R M)$. -/
theorem le_colon_univ_ideal_smul_top (I : Ideal R) :
    I ≤ (I • (⊤ : Submodule R M)).colon Set.univ :=
  smul_top_le_iff_le_colon_univ.mp le_rfl

end MultiplicationAdjunction

section MultiplicationInf

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.IsMultiplication R M]

/-- In a multiplication module, if a prime submodule $P$ contains $N_1 \sqcap N_2$, then
$N_1 \le P$ or $N_2 \le P$. -/
theorem IsPrime.inf_le {P N₁ N₂ : Submodule R M} (hP : P.IsPrime) (h : N₁ ⊓ N₂ ≤ P) :
    N₁ ≤ P ∨ N₂ ≤ P := by
  let I₁ : Ideal R := N₁.colon Set.univ
  let I₂ : Ideal R := N₂.colon Set.univ
  have hmul : (I₁ * I₂) • (⊤ : Submodule R M) ≤ N₁ ⊓ N₂ := by
    refine le_inf ?_ ?_
    · rw [mul_smul]
      exact (smul_mono le_rfl le_top).trans_eq (colon_univ_smul_top_eq N₁)
    · rw [mul_comm, mul_smul]
      exact (smul_mono le_rfl le_top).trans_eq (colon_univ_smul_top_eq N₂)
  have hcol : I₁ * I₂ ≤ P.colon Set.univ :=
    smul_top_le_iff_le_colon_univ.mp (hmul.trans h)
  rcases hP.isPrime_colon_univ.mul_le.mp hcol with h₁ | h₂
  · left
    rw [← colon_univ_smul_top_eq N₁]
    exact smul_top_le_iff_le_colon_univ.mpr h₁
  · right
    rw [← colon_univ_smul_top_eq N₂]
    exact smul_top_le_iff_le_colon_univ.mpr h₂

/-- In any multiplication module, `Submodule.primeRadical` distributes over binary
intersections. -/
theorem primeRadical_inf (N₁ N₂ : Submodule R M) :
    (N₁ ⊓ N₂).primeRadical = N₁.primeRadical ⊓ N₂.primeRadical := by
  refine le_antisymm
    (le_inf (primeRadical_mono inf_le_left) (primeRadical_mono inf_le_right)) ?_
  refine le_sInf fun P ⟨hNP, hP⟩ ↦ ?_
  rcases hP.inf_le hNP with h₁ | h₂
  · exact inf_le_left.trans (primeRadical_le_of_isPrime h₁ hP)
  · exact inf_le_right.trans (primeRadical_le_of_isPrime h₂ hP)

/-- In any multiplication module, `Submodule.primeRadical` distributes over nonempty finite
intersections `Finset.inf'`. -/
theorem primeRadical_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (N : ι → Submodule R M) :
    (s.inf' hs N).primeRadical = s.inf' hs fun i ↦ (N i).primeRadical := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => rfl
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht, primeRadical_inf, ih]

end MultiplicationInf

section MultiplicationFiniteCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- In a finitely generated multiplication module over a commutative ring, if $m \in M$ avoids
every prime submodule of $M$ containing $N$, then
$(N.\mathrm{primeRadical} :_R \{m\}) = \sqrt{(N :_R \{m\})}$. -/
theorem colon_singleton_primeRadical [Module.Finite R M] [Module.IsMultiplication R M]
    {N : Submodule R M} {m : M}
    (hm : ∀ P : Submodule R M, P.IsPrime → N ≤ P → m ∉ P) :
    N.primeRadical.colon {m} = (N.colon {m}).radical := by
  have hann_N : Module.annihilator R M ≤ N.colon Set.univ := fun r hr ↦
    mem_colon_univ_iff.mpr fun z ↦ (Module.mem_annihilator.mp hr z).symm ▸ N.zero_mem
  refine le_antisymm (fun a ha ↦ ?_) (radical_colon_singleton_le_colon_singleton_primeRadical N m)
  rw [mem_colon_singleton] at ha
  have ha_univ : a ∈ (N.colon Set.univ).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨hNQ, hQ⟩
    have hann : Module.annihilator R M ≤ Q := hann_N.trans hNQ
    have hcol_eq : (Q • (⊤ : Submodule R M)).colon Set.univ = Q :=
      colon_univ_smul_top_eq_self hann
    have hP : (Q • (⊤ : Submodule R M)).IsPrime :=
      isPrime_iff_isPrime_colon_univ.mpr (by rwa [hcol_eq])
    have hNP : N ≤ Q • (⊤ : Submodule R M) := by
      rw [← colon_univ_smul_top_eq N]
      exact smul_mono_left hNQ
    have ham : a • m ∈ Q • (⊤ : Submodule R M) := mem_primeRadical_iff.mp ha (Q • ⊤) hNP hP
    have hmP : m ∉ Q • (⊤ : Submodule R M) := hm (Q • ⊤) hP hNP
    have ha_col : a ∈ (Q • (⊤ : Submodule R M)).colon Set.univ :=
      hP.mem_colon_univ_of_smul_mem ham hmP
    rwa [hcol_eq] at ha_col
  exact Ideal.radical_mono (colon_mono le_rfl (Set.subset_univ {m})) ha_univ

/-- Order cancellation of ideal actions on a finitely generated faithful multiplication module:
$I \cdot \top \le J \cdot \top$ if and only if $I \le J$. -/
theorem ideal_smul_top_le_ideal_smul_top_iff [Module.Finite R M] [FaithfulSMul R M]
    [Module.IsMultiplication R M] {I J : Ideal R} :
    I • (⊤ : Submodule R M) ≤ J • (⊤ : Submodule R M) ↔ I ≤ J := by
  rw [smul_top_le_iff_le_colon_univ, colon_univ_smul_top_of_faithful]

/-- Equality cancellation of ideal actions on a finitely generated faithful multiplication module:
$I \cdot \top = J \cdot \top$ if and only if $I = J$. -/
theorem ideal_smul_top_eq_ideal_smul_top_iff [Module.Finite R M] [FaithfulSMul R M]
    [Module.IsMultiplication R M] {I J : Ideal R} :
    I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M) ↔ I = J := by
  rw [le_antisymm_iff, le_antisymm_iff, ideal_smul_top_le_ideal_smul_top_iff,
    ideal_smul_top_le_ideal_smul_top_iff]

end MultiplicationFiniteCommRing

/-! ### Concrete witnesses over `ℤ` -/

section IntWitnesses

/-- The zero $\mathbb{Z}$-submodule of the divisible torsion quotient $\mathbb{Q} / \mathbb{Z}$ is
proper. -/
theorem bot_quotient_rat_int_ne_top :
    (⊥ : Submodule ℤ (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) ≠ ⊤ := by
  intro htop
  have hmem : (LinearMap.range (Algebra.linearMap ℤ ℚ)).mkQ (1 / 2 : ℚ) ∈
      (⊥ : Submodule ℤ (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))) :=
    htop.symm ▸ mem_top
  rw [mem_bot, ← LinearMap.mem_ker, ker_mkQ, LinearMap.mem_range] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hmul : (2 : ℚ) * (Algebra.linearMap ℤ ℚ z) = 1 := by
    rw [hz]
    norm_num
  have hmul_int : ((2 * z : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    simpa only [Algebra.linearMap_apply, eq_intCast] using hmul
  have hz_eq : 2 * z = 1 := Int.cast_injective hmul_int
  omega

/-- Over $\mathbb{Z}$, the prime radical of $\bot$ in $\mathbb{Q} / \mathbb{Z}$ is $\top$ because
$\mathbb{Q} / \mathbb{Z}$ admits no prime $\mathbb{Z}$-submodules. -/
theorem primeRadical_bot_quotient_rat_int :
    (⊥ : Submodule ℤ (ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ))).primeRadical = ⊤ := by
  set K : Submodule ℤ ℚ := LinearMap.range (Algebra.linearMap ℤ ℚ)
  rw [primeRadical_eq_top_iff]
  rintro P - hP
  have hQ : (P.comap K.mkQ).IsPrime := isPrime_comap_mkQ_iff.mpr hP
  have hKQ : K ≤ P.comap K.mkQ := (ker_mkQ K).symm.trans_le (comap_mono bot_le)
  have hnot_all : ¬ ∀ x : ℚ, x ∈ P.comap K.mkQ :=
    fun hall ↦ hQ.ne_top (eq_top_iff'.mpr hall)
  push Not at hnot_all
  obtain ⟨x₀, hx₀⟩ := hnot_all
  have hcol_bot : (P.comap K.mkQ).colon Set.univ = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    rw [Ideal.mem_bot]
    by_contra hr0
    have hr_rat : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr0
    have hx₀_eq : r • (x₀ / (r : ℚ)) = x₀ := by
      rw [zsmul_eq_mul, mul_div_cancel₀ _ hr_rat]
    exact hx₀ (hx₀_eq ▸ mem_colon_univ_iff.mp hr (x₀ / (r : ℚ)))
  refine hQ.ne_top (eq_top_iff'.mpr fun q ↦ ?_)
  have hden_ne : (q.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hden_notMem : (q.den : ℤ) ∉ (P.comap K.mkQ).colon Set.univ := by
    rw [hcol_bot, Ideal.mem_bot]
    exact hden_ne
  have hnum_mem : (q.den : ℤ) • q ∈ P.comap K.mkQ := by
    apply hKQ
    rw [LinearMap.mem_range]
    refine ⟨q.num, ?_⟩
    simp only [Algebra.linearMap_apply, eq_intCast, zsmul_eq_mul, Int.cast_natCast]
    rw [mul_comm, Rat.mul_den_eq_num]
  exact hQ.mem_of_smul_mem hnum_mem hden_notMem

end IntWitnesses

end Submodule
