/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.HodgeFiltration
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Length

/-!
# Filtered Torsion Modules and Divisibility-Adapted Frobenius Maps

This module establishes the foundational category $\mathcal{MF}_{\mathrm{tor}}^{f, [a, b]}$ of
finite-length uniformizer-power-torsion filtered $\mathcal{O}_0$-modules equipped with
divisibility-adapted $\sigma$-semilinear Frobenius maps $\varphi_i : \mathrm{Fil}^i M \to M$
(J.-M. Fontaine and G. Laffaille, *Ann. Sci. Éc. Norm. Supér.* (4) **15** (1982), §1.1–1.6):

1. **Semilinear length invariance and uniformizer-torsion socles**: order isomorphism of submodule
   lattices under bijective $\sigma$-semilinear maps, preservation of `Module.length`, automatic
   bijectivity of surjective $\sigma$-semilinear maps between finite-length modules of equal length,
   and nontriviality of the $p_0$-socle $M[p_0]$ on nontrivial $p_0$-power-torsion modules.
2. **Fontaine–Laffaille torsion modules and preadditive category**: `FLModule`, `FLHom`,
   `IsStrictFLHom`, `CategoryTheory.Category`, and `CategoryTheory.Preadditive`.
3. **Basic constructions and concrete non-vacuity witnesses**: bridge to
   `Submodule.IsExhaustiveSeparatedDecreasing`, bounded strong-divisibility equivalence over
   `Finset.Icc a b`, zero object, direct sum `directSumFLModule`, mod-$p$ rank-one objects
   `rankOneModPFLModule`, and genuine $p^m$-torsion Tate objects `rankOneZModPowFLModule`.

## Main declarations

* `NumberTheory.FontaineLaffaille.submoduleOrderIsoOfSemilinearEquiv`,
  `NumberTheory.FontaineLaffaille.length_eq_of_semilinearEquiv`,
  `NumberTheory.FontaineLaffaille.bijective_of_surjective_of_length_eq`,
  `NumberTheory.FontaineLaffaille.exists_ne_zero_smul_eq_zero_of_torsion`
* `NumberTheory.FontaineLaffaille.FLModule`,
  `NumberTheory.FontaineLaffaille.FLHom`,
  `NumberTheory.FontaineLaffaille.IsStrictFLHom`,
  `NumberTheory.FontaineLaffaille.instCategoryFLModule`,
  `NumberTheory.FontaineLaffaille.instPreadditiveFLModule`
* `NumberTheory.FontaineLaffaille.FLModule.isExhaustiveSeparatedDecreasing`,
  `NumberTheory.FontaineLaffaille.FLModule.iSup_range_phi_Icc_eq_top`,
  `NumberTheory.FontaineLaffaille.zeroFLModule`,
  `NumberTheory.FontaineLaffaille.directSumFLModule`,
  `NumberTheory.FontaineLaffaille.rankOneModPFLModule`,
  `NumberTheory.FontaineLaffaille.rankOneZModPowFLModule`,
  `NumberTheory.FontaineLaffaille.nontrivial_rankOneZModPowFLModule`
-/

public section

open CategoryTheory

namespace PaperLib.NumberTheory.FontaineLaffaille

/-! ### 1. Semilinear length invariance and uniformizer-torsion socles -/

section SemilinearLength

variable {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S)
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module S N]

/-- Surjectivity typeclass witness for `(σ : R →+* S)` induced by a ring equivalence `σ`. -/
theorem ringHomSurjective_of_ringEquiv : RingHomSurjective (σ : R →+* S) :=
  ⟨σ.surjective⟩

/-- A bijective $\sigma$-semilinear map across a ring isomorphism $\sigma : R \simeq+* S$ induces an
order isomorphism between the submodule lattices `Submodule R M` and `Submodule S N`. -/
@[expose] noncomputable def submoduleOrderIsoOfSemilinearEquiv
    {f : M →ₛₗ[(σ : R →+* S)] N} (hf : Function.Bijective f) :
    Submodule R M ≃o Submodule S N := by
  have : RingHomSurjective (σ : R →+* S) := ringHomSurjective_of_ringEquiv σ
  exact Submodule.orderIsoMapComapOfBijective f hf

/-- A bijective $\sigma$-semilinear map across a ring isomorphism preserves Jordan–Hölder module
length (`Module.length`). -/
theorem length_eq_of_semilinearEquiv
    {f : M →ₛₗ[(σ : R →+* S)] N} (hf : Function.Bijective f) :
    Module.length R M = Module.length S N := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso (submoduleOrderIsoOfSemilinearEquiv σ hf)

/-- Every surjective $\sigma$-semilinear map from a finite-length $R$-module $M$ to an $S$-module
$N$ of the same Jordan–Hölder length is automatically bijective. -/
theorem bijective_of_surjective_of_length_eq
    [IsNoetherian R M] [IsArtinian R M]
    {f : M →ₛₗ[(σ : R →+* S)] N} (hf : Function.Surjective f)
    (hlen : Module.length R M = Module.length S N) :
    Function.Bijective f := by
  refine ⟨?_, hf⟩
  let K : Submodule R M := LinearMap.ker f
  have hrel : ∀ a b : M, K.quotientRel.r a b → f a = f b := by
    intro a b hab
    have hmem : a - b ∈ K := (Submodule.quotientRel_def K).mp hab
    have hsub : f (a - b) = 0 := hmem
    rwa [map_sub, sub_eq_zero] at hsub
  let g : (M ⧸ K) →ₛₗ[(σ : R →+* S)] N :=
    { toFun := fun q ↦ Quotient.liftOn' q f hrel
      map_add' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective K y
        exact map_add f a b
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
        exact map_smulₛₗ f r a }
  have hg_inj : Function.Injective g := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective K y
    apply (Submodule.Quotient.eq K).mpr
    change f (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hlenQ : Module.length R (M ⧸ K) = Module.length R M :=
    (length_eq_of_semilinearEquiv σ ⟨hg_inj, hg_surj⟩).trans hlen.symm
  have hexactK : Function.Exact K.subtype K.mkQ := by
    intro x
    simp [Submodule.Quotient.mk_eq_zero]
  have hexact : Module.length R M = Module.length R K + Module.length R (M ⧸ K) :=
    Module.length_eq_add_of_exact K.subtype K.mkQ
      (Submodule.injective_subtype K) (Submodule.mkQ_surjective K) hexactK
  rw [hlenQ] at hexact
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top (R := R) (M := M))
  rw [← hm] at hexact
  have hK0 : Module.length R K = 0 := by
    cases hK : Module.length R K with
    | top =>
      rw [hK, top_add] at hexact
      exact absurd hexact (ENat.natCast_ne_top m)
    | coe k =>
      rw [hK, ← Nat.cast_add] at hexact
      have hnat : m = k + m := Nat.cast_injective (R := ℕ∞) hexact
      have hk0 : k = 0 := by omega
      simp [hk0]
  have hsub : Subsingleton K := (Module.length_eq_zero_iff (R := R) (M := K)).mp hK0
  have hKbot : K = ⊥ := Submodule.eq_bot_of_subsingleton
  exact LinearMap.ker_eq_bot.mp hKbot

end SemilinearLength

section TorsionSocle

/-- On any nontrivial $p_0$-power-torsion module $M$ over a commutative ring $\mathcal{O}_0$, there
exists a nonzero element $y \in M$ annihilated by $p_0$. -/
theorem exists_ne_zero_smul_eq_zero_of_torsion
    {O₀ : Type*} [CommRing O₀] (p₀ : O₀)
    {M : Type*} [AddCommGroup M] [Module O₀ M] [Nontrivial M]
    (htors : ∀ x : M, ∃ m : ℕ, (p₀ ^ m) • x = 0) :
    ∃ y : M, y ≠ 0 ∧ p₀ • y = 0 := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let m : ℕ := Nat.find (htors x)
  have hm_spec : (p₀ ^ m) • x = 0 := Nat.find_spec (htors x)
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0, pow_zero, one_smul] at hm_spec
    exact hx hm_spec
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  have hmk : m = k + 1 := hk
  refine ⟨(p₀ ^ k) • x, ?_, ?_⟩
  · have hlt : k < m := by omega
    exact Nat.find_min (htors x) hlt
  · rw [smul_smul, ← pow_succ', ← hmk]
    exact hm_spec

end TorsionSocle

/-! ### 2. Fontaine–Laffaille torsion modules and morphisms -/

universe u

/-- A **Fontaine–Laffaille torsion module** $M \in \mathcal{MF}_{\mathrm{tor}}^{f, [a, b]}$ over
$(\mathcal{O}_0, p_0, \sigma)$ with Hodge–Tate filtration amplitude in $[a, b]$: a finite-length
$p_0$-power-torsion $\mathcal{O}_0$-module equipped with a decreasing filtration supported on
$[a, b]$ and divisibility-compatible, strongly divisible $\sigma$-semilinear Frobenius maps
$\varphi_i : \mathrm{Fil}^i M \to M$. -/
structure FLModule (O₀ : Type u) [CommRing O₀] (p₀ : O₀) (σ : O₀ ≃+* O₀) (a b : ℤ) where
  /-- Underlying $\mathcal{O}_0$-module carrier. -/
  carrier : Type u
  /-- Additive group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- $\mathcal{O}_0$-module structure on `carrier`. -/
  [module : Module O₀ carrier]
  /-- Noetherian condition on `carrier` (part of finite length). -/
  [isNoetherian : IsNoetherian O₀ carrier]
  /-- Artinian condition on `carrier` (part of finite length). -/
  [isArtinian : IsArtinian O₀ carrier]
  /-- Uniformizer-power torsion: every element is annihilated by a power of $p_0$. -/
  torsion : ∀ x : carrier, ∃ m : ℕ, (p₀ ^ m) • x = 0
  /-- Decreasing $\mathbb{Z}$-filtration $\mathrm{Fil}^i M \le M$. -/
  fil : ℤ → Submodule O₀ carrier
  /-- Antitonicity $i \le j \implies \mathrm{Fil}^j M \le \mathrm{Fil}^i M$. -/
  fil_antitone : Antitone fil
  /-- Exhaustiveness bound: $\mathrm{Fil}^i M = \top$ for all $i \le a$. -/
  fil_top : ∀ i : ℤ, i ≤ a → fil i = ⊤
  /-- Separation bound: $\mathrm{Fil}^i M = \bot$ for all $i > b$. -/
  fil_bot : ∀ i : ℤ, b < i → fil i = ⊥
  /-- Semilinear Frobenius maps $\varphi_i : \mathrm{Fil}^i M \to M$. -/
  phi : ∀ i : ℤ, fil i →ₛₗ[(σ : O₀ →+* O₀)] carrier
  /-- Compatibility $\varphi_i|_{\mathrm{Fil}^{i+1} M} = p_0 \cdot \varphi_{i+1}$. -/
  phi_step :
    ∀ (i : ℤ) (x : fil (i + 1)),
      phi i ⟨x.1, fil_antitone (by omega) x.2⟩ = p₀ • phi (i + 1) x
  /-- Strong divisibility: $\mathcal{O}_0$-span of all $\varphi_i(\mathrm{Fil}^i M)$ equals $M$. -/
  strong_divisibility :
    ∀ y : carrier, y ∈ Submodule.span O₀ {z | ∃ (i : ℤ) (x : fil i), phi i x = z}

instance instAddCommGroupFLCarrier {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀}
    {a b : ℤ} (M : FLModule O₀ p₀ σ a b) : AddCommGroup M.carrier :=
  M.addCommGroup

instance instModuleFLCarrier {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀}
    {a b : ℤ} (M : FLModule O₀ p₀ σ a b) : Module O₀ M.carrier :=
  M.module

@[expose] instance instIsNoetherianFLCarrier {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀}
    {a b : ℤ} (M : FLModule O₀ p₀ σ a b) : IsNoetherian O₀ M.carrier :=
  M.isNoetherian

@[expose] instance instIsArtinianFLCarrier {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀}
    {a b : ℤ} (M : FLModule O₀ p₀ σ a b) : IsArtinian O₀ M.carrier :=
  M.isArtinian

namespace FLModule

section BasicAPI

variable {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀} {a b : ℤ}

/-- Coercion from a `FLModule` object to its underlying carrier type. -/
instance instCoeSort : CoeSort (FLModule O₀ p₀ σ a b) (Type u) :=
  ⟨FLModule.carrier⟩

/-- The $\mathcal{O}_0$-submodule image $\varphi_i(\mathrm{Fil}^i M) \le M$ of the $i$-th Frobenius
map. -/
@[expose] def phiRange (M : FLModule O₀ p₀ σ a b) (i : ℤ) : Submodule O₀ M.carrier :=
  have : RingHomSurjective (σ : O₀ →+* O₀) := ⟨σ.surjective⟩
  LinearMap.range (M.phi i)

/-- Membership in `M.phiRange i` means lying in the set-theoretic image of `M.phi i`. -/
@[grind =]
theorem mem_phiRange_iff (M : FLModule O₀ p₀ σ a b) (i : ℤ) (y : M.carrier) :
    y ∈ M.phiRange i ↔ ∃ x : M.fil i, M.phi i x = y :=
  Iff.rfl

/-- Strong divisibility restated as `(⨆ i : ℤ, M.phiRange i) = ⊤`. -/
theorem iSup_phiRange_eq_top (M : FLModule O₀ p₀ σ a b) :
    (⨆ i : ℤ, M.phiRange i) = ⊤ := by
  apply top_unique
  intro y _
  have hy := M.strong_divisibility y
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro z ⟨i, x, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨x, rfl⟩
  · exact Submodule.zero_mem _
  · intro x₁ x₂ _ _ h₁ h₂
    exact Submodule.add_mem _ h₁ h₂
  · intro r x₁ _ h₁
    exact Submodule.smul_mem _ r h₁

/-- Transporting `M.phi` across an equality of filtration indices $i = j$. -/
theorem phi_congr_index (M : FLModule O₀ p₀ σ a b) {i j : ℤ} (hij : i = j)
    (x : M.fil i) (z : M.fil j) (hxz : x.1 = z.1) :
    M.phi i x = M.phi j z := by
  subst hij
  have heq : x = z := Subtype.ext hxz
  rw [heq]

/-- Every Fontaine–Laffaille module has finite Jordan–Hölder length over $\mathcal{O}_0$. -/
theorem isFiniteLength (M : FLModule O₀ p₀ σ a b) : IsFiniteLength O₀ M.carrier :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨M.isNoetherian, M.isArtinian⟩

/-- The filtration of any `FLModule` is exhaustive, separated, and decreasing in the sense of
`Submodule.IsExhaustiveSeparatedDecreasing`. -/
theorem isExhaustiveSeparatedDecreasing (M : FLModule O₀ p₀ σ a b) :
    Submodule.IsExhaustiveSeparatedDecreasing M.fil := by
  refine ⟨M.fil_antitone, ?_, ?_⟩
  · apply top_unique
    rw [← M.fil_top a le_rfl]
    exact le_iSup M.fil a
  · apply bot_unique
    have hbot : M.fil (b + 1) = ⊥ := M.fil_bot (b + 1) (by omega)
    rw [← hbot]
    exact iInf_le M.fil (b + 1)

/-- Iterated step compatibility: for $k \in \mathbb{N}$ and $x \in \mathrm{Fil}^{i + k} M$,
$\varphi_i(x) = p_0^k \cdot \varphi_{i + k}(x)$. -/
theorem phi_step_nat (M : FLModule O₀ p₀ σ a b) (i : ℤ) (k : ℕ)
    (x : M.fil (i + k)) :
    M.phi i ⟨x.1, M.fil_antitone (by omega) x.2⟩ = (p₀ ^ k) • M.phi (i + k) x := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_smul]
    exact M.phi_congr_index (by omega) _ x rfl
  | succ k ih =>
    have heq : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by omega
    let x' : M.fil (i + 1 + k) := ⟨x.1, by
      rw [heq]
      exact x.2⟩
    have h1 := M.phi_step i ⟨x.1, M.fil_antitone (by omega) x.2⟩
    have h2 := ih (i + 1) x'
    have h3 : M.phi (i + 1 + k) x' = M.phi (i + (k + 1 : ℕ)) x :=
      M.phi_congr_index heq x' x rfl
    calc
      M.phi i ⟨x.1, M.fil_antitone (by omega) x.2⟩
          = p₀ • M.phi (i + 1) ⟨x'.1, M.fil_antitone (by omega) x'.2⟩ := h1
      _ = p₀ • ((p₀ ^ k) • M.phi (i + 1 + k) x') := by rw [h2]
      _ = (p₀ ^ (k + 1)) • M.phi (i + (k + 1 : ℕ)) x := by
          rw [h3, smul_smul, ← pow_succ']

/-- When $a \le b$, the ranges of $\varphi_i$ over $i \in [a, b]$ already span all of $M$. -/
theorem iSup_range_phi_Icc_eq_top (M : FLModule O₀ p₀ σ a b) (hab : a ≤ b) :
    (⨆ i ∈ Finset.Icc a b, M.phiRange i) = ⊤ := by
  apply top_unique
  rw [← M.iSup_phiRange_eq_top]
  refine iSup_le fun i ↦ ?_
  by_cases hia : i < a
  · refine le_trans ?_ (le_biSup M.phiRange (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
    intro y hy
    obtain ⟨x, hx_y⟩ := hy
    let k : ℕ := (a - i).toNat
    have hik : i + (k : ℤ) = a := by omega
    have hxa_top : x.1 ∈ M.fil a := by
      rw [M.fil_top a le_rfl]
      trivial
    let xa : M.fil a := ⟨x.1, hxa_top⟩
    let xik : M.fil (i + k) := ⟨x.1, by
      rw [hik]
      exact hxa_top⟩
    have hstep := M.phi_step_nat i k xik
    have hx_eq : (⟨xik.1, M.fil_antitone (by omega) xik.2⟩ : M.fil i) = x := Subtype.ext rfl
    have hcongr : M.phi (i + k) xik = M.phi a xa :=
      M.phi_congr_index hik xik xa rfl
    have hy' : y = (p₀ ^ k) • M.phi a xa := by
      calc
        y = M.phi i x := hx_y.symm
        _ = M.phi i ⟨xik.1, M.fil_antitone (by omega) xik.2⟩ := congrArg (M.phi i) hx_eq.symm
        _ = (p₀ ^ k) • M.phi (i + k) xik := hstep
        _ = (p₀ ^ k) • M.phi a xa := congrArg ((p₀ ^ k) • ·) hcongr
    rw [hy']
    exact Submodule.smul_mem _ (p₀ ^ k) ⟨xa, rfl⟩
  · by_cases hib : b < i
    · intro y hy
      obtain ⟨x, rfl⟩ := hy
      have hx0 : x = 0 := by
        apply Subtype.ext
        have hmem : x.1 ∈ (⊥ : Submodule O₀ M.carrier) := M.fil_bot i hib ▸ x.2
        exact (Submodule.mem_bot O₀).mp hmem
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
    · exact le_biSup M.phiRange (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

end BasicAPI

end FLModule

/-! ### 3. Morphisms, strictness predicate, and preadditive category -/

section Morphisms

variable {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀} {a b : ℤ}

/-- A morphism $f : M \to N$ in $\mathcal{MF}_{\mathrm{tor}}^{f, [a, b]}$ is an
$\mathcal{O}_0$-linear map preserving all filtration steps and intertwining every $\varphi_i$. -/
@[ext]
structure FLHom (M N : FLModule O₀ p₀ σ a b) where
  /-- Underlying $\mathcal{O}_0$-linear map. -/
  hom : M.carrier →ₗ[O₀] N.carrier
  /-- Filtration compatibility $f(\mathrm{Fil}^i M) \le \mathrm{Fil}^i N$. -/
  map_fil : ∀ i : ℤ, (M.fil i).map hom ≤ N.fil i
  /-- Frobenius equivariance $f(\varphi_i^M(x)) = \varphi_i^N(f(x))$. -/
  comm_phi :
    ∀ (i : ℤ) (x : M.fil i),
      hom (M.phi i x) = N.phi i ⟨hom x.1, map_fil i (Submodule.mem_map_of_mem x.2)⟩

namespace FLHom

/-- Identity morphism on a Fontaine–Laffaille module. -/
@[expose] def id (M : FLModule O₀ p₀ σ a b) : FLHom M M where
  hom := LinearMap.id
  map_fil _ := by simp
  comm_phi _ _ := rfl

/-- Composition of morphisms of Fontaine–Laffaille modules. -/
@[expose] def comp {L M N : FLModule O₀ p₀ σ a b} (g : FLHom M N) (f : FLHom L M) : FLHom L N where
  hom := g.hom.comp f.hom
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact g.map_fil i (Submodule.mem_map_of_mem (f.map_fil i (Submodule.mem_map_of_mem hx)))
  comm_phi i x := by
    simp only [LinearMap.comp_apply]
    rw [f.comm_phi i x, g.comm_phi i]

instance instZero (M N : FLModule O₀ p₀ σ a b) : Zero (FLHom M N) where
  zero :=
    { hom := 0
      map_fil := fun _ ↦ by simp
      comm_phi := fun i _ ↦ by
        change 0 = N.phi i 0
        exact (map_zero (N.phi i)).symm }

instance instAdd (M N : FLModule O₀ p₀ σ a b) : Add (FLHom M N) where
  add f g :=
    { hom := f.hom + g.hom
      map_fil := fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩
        exact (N.fil i).add_mem
          (f.map_fil i (Submodule.mem_map_of_mem hx))
          (g.map_fil i (Submodule.mem_map_of_mem hx))
      comm_phi := fun i x ↦ by
        simp only [LinearMap.add_apply]
        rw [f.comm_phi i x, g.comm_phi i x, ← map_add]
        rfl }

instance instNeg (M N : FLModule O₀ p₀ σ a b) : Neg (FLHom M N) where
  neg f :=
    { hom := -f.hom
      map_fil := fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩
        exact (N.fil i).neg_mem (f.map_fil i (Submodule.mem_map_of_mem hx))
      comm_phi := fun i x ↦ by
        simp only [LinearMap.neg_apply]
        rw [f.comm_phi i x, ← map_neg]
        rfl }

instance instSub (M N : FLModule O₀ p₀ σ a b) : Sub (FLHom M N) where
  sub f g :=
    { hom := f.hom - g.hom
      map_fil := fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩
        exact (N.fil i).sub_mem
          (f.map_fil i (Submodule.mem_map_of_mem hx))
          (g.map_fil i (Submodule.mem_map_of_mem hx))
      comm_phi := fun i x ↦ by
        simp only [LinearMap.sub_apply]
        rw [f.comm_phi i x, g.comm_phi i x, ← map_sub]
        rfl }

instance instAddCommGroup (M N : FLModule O₀ p₀ σ a b) : AddCommGroup (FLHom M N) where
  add_assoc _ _ _ := FLHom.ext (add_assoc _ _ _)
  zero_add _ := FLHom.ext (zero_add _)
  add_zero _ := FLHom.ext (add_zero _)
  nsmul n f :=
    { hom := n • f.hom
      map_fil := fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩
        exact (N.fil i).nsmul_mem (f.map_fil i (Submodule.mem_map_of_mem hx)) n
      comm_phi := fun i x ↦ by
        change n • f.hom (M.phi i x) = _
        rw [f.comm_phi i x, ← map_nsmul]
        rfl }
  nsmul_zero _ := FLHom.ext (zero_nsmul _)
  nsmul_succ n f := FLHom.ext (succ_nsmul f.hom n)
  zsmul n f :=
    { hom := n • f.hom
      map_fil := fun i ↦ by
        rintro _ ⟨x, hx, rfl⟩
        exact zsmul_mem (f.map_fil i (Submodule.mem_map_of_mem hx)) n
      comm_phi := fun i x ↦ by
        change n • f.hom (M.phi i x) = _
        rw [f.comm_phi i x, ← map_zsmul]
        rfl }
  zsmul_zero' _ := FLHom.ext (zero_zsmul _)
  zsmul_succ' n f := FLHom.ext (SubNegMonoid.zsmul_succ' n f.hom)
  zsmul_neg' n f := FLHom.ext (SubNegMonoid.zsmul_neg' n f.hom)
  neg_add_cancel _ := FLHom.ext (neg_add_cancel _)
  sub_eq_add_neg f g := FLHom.ext (sub_eq_add_neg f.hom g.hom)
  add_comm _ _ := FLHom.ext (add_comm _ _)

@[simp, grind =]
theorem zero_hom (M N : FLModule O₀ p₀ σ a b) : (0 : FLHom M N).hom = 0 := rfl

@[simp, grind =]
theorem add_hom {M N : FLModule O₀ p₀ σ a b} (f g : FLHom M N) :
    (f + g).hom = f.hom + g.hom := rfl

@[simp, grind =]
theorem neg_hom {M N : FLModule O₀ p₀ σ a b} (f : FLHom M N) : (-f).hom = -f.hom := rfl

@[simp, grind =]
theorem sub_hom {M N : FLModule O₀ p₀ σ a b} (f g : FLHom M N) :
    (f - g).hom = f.hom - g.hom := rfl

end FLHom

/-- A morphism $f : M \to N$ of Fontaine–Laffaille modules is **strict** if
$f(\mathrm{Fil}^i M) = \mathrm{im}(f) \cap \mathrm{Fil}^i N$ for all $i \in \mathbb{Z}$. -/
@[expose] def IsStrictFLHom {M N : FLModule O₀ p₀ σ a b} (f : FLHom M N) : Prop :=
  ∀ i : ℤ, (M.fil i).map f.hom = LinearMap.range f.hom ⊓ N.fil i

/-- Unfolded definition of `IsStrictFLHom`. -/
theorem isStrictFLHom_def {M N : FLModule O₀ p₀ σ a b} (f : FLHom M N) :
    IsStrictFLHom f =
      (∀ i : ℤ, (M.fil i).map f.hom = LinearMap.range f.hom ⊓ N.fil i) := rfl

/-- Category instance on `FLModule O₀ p₀ σ a b`. -/
instance instCategoryFLModule : Category (FLModule O₀ p₀ σ a b) where
  Hom M N := FLHom M N
  id M := FLHom.id M
  comp f g := FLHom.comp g f
  id_comp _ := FLHom.ext (LinearMap.ext fun _ ↦ rfl)
  comp_id _ := FLHom.ext (LinearMap.ext fun _ ↦ rfl)
  assoc _ _ _ := FLHom.ext (LinearMap.ext fun _ ↦ rfl)

/-- Preadditive category structure on `FLModule O₀ p₀ σ a b`. -/
instance instPreadditiveFLModule : Preadditive (FLModule O₀ p₀ σ a b) where
  homGroup M N := FLHom.instAddCommGroup M N
  add_comp _ _ _ _ _ g := FLHom.ext (LinearMap.ext fun _ ↦ map_add g.hom _ _)
  comp_add _ _ _ _ _ _ := FLHom.ext (LinearMap.ext fun _ ↦ rfl)

@[simp]
theorem category_id_hom (M : FLModule O₀ p₀ σ a b) :
    FLHom.hom (𝟙 M) = LinearMap.id := rfl

@[simp]
theorem category_comp_hom {L M N : FLModule O₀ p₀ σ a b} (f : L ⟶ M) (g : M ⟶ N) :
    FLHom.hom (f ≫ g) = (FLHom.hom g).comp (FLHom.hom f) := rfl

end Morphisms

/-! ### 4. Zero object, direct sums, and concrete rank-one Tate witnesses -/

section ConcreteConstructions

/-- The zero Fontaine–Laffaille module on `PUnit`. -/
@[expose] def zeroFLModule (O₀ : Type u) [CommRing O₀] (p₀ : O₀) (σ : O₀ ≃+* O₀) (a b : ℤ) :
    FLModule O₀ p₀ σ a b where
  carrier := PUnit
  torsion _ := ⟨0, Subsingleton.elim _ _⟩
  fil _ := ⊥
  fil_antitone _ _ _ := le_rfl
  fil_top _ _ := Subsingleton.elim _ _
  fil_bot _ _ := rfl
  phi _ := 0
  phi_step _ _ := Subsingleton.elim _ _
  strong_divisibility y := by
    have hy : y = 0 := Subsingleton.elim y 0
    rw [hy]
    exact Submodule.zero_mem _

/-- Componentwise $\sigma$-semilinear Frobenius map on the product filtration step. -/
@[expose] def directSumPhi {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀} {a b : ℤ}
    (M N : FLModule O₀ p₀ σ a b) (i : ℤ) :
    ((M.fil i).prod (N.fil i)) →ₛₗ[(σ : O₀ →+* O₀)] M.carrier × N.carrier where
  toFun z := (M.phi i ⟨z.1.1, z.2.1⟩, N.phi i ⟨z.1.2, z.2.2⟩)
  map_add' x y := Prod.ext
    (map_add (M.phi i) ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩)
    (map_add (N.phi i) ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩)
  map_smul' r x := Prod.ext
    (map_smulₛₗ (M.phi i) r ⟨x.1.1, x.2.1⟩)
    (map_smulₛₗ (N.phi i) r ⟨x.1.2, x.2.2⟩)

/-- Componentwise direct sum $M \oplus N$ of two Fontaine–Laffaille modules. -/
@[expose] def directSumFLModule {O₀ : Type u} [CommRing O₀] {p₀ : O₀} {σ : O₀ ≃+* O₀} {a b : ℤ}
    (M N : FLModule O₀ p₀ σ a b) :
    FLModule O₀ p₀ σ a b where
  carrier := M.carrier × N.carrier
  torsion z := by
    obtain ⟨m₁, hm₁⟩ := M.torsion z.1
    obtain ⟨m₂, hm₂⟩ := N.torsion z.2
    have h1 : (p₀ ^ max m₁ m₂) • z.1 = 0 := by
      rw [show max m₁ m₂ = (max m₁ m₂ - m₁) + m₁ by omega, pow_add, mul_smul, hm₁, smul_zero]
    have h2 : (p₀ ^ max m₁ m₂) • z.2 = 0 := by
      rw [show max m₁ m₂ = (max m₁ m₂ - m₂) + m₂ by omega, pow_add, mul_smul, hm₂, smul_zero]
    exact ⟨max m₁ m₂, Prod.ext h1 h2⟩
  fil i := (M.fil i).prod (N.fil i)
  fil_antitone i j hij := Submodule.prod_mono (M.fil_antitone hij) (N.fil_antitone hij)
  fil_top i hi := by
    rw [M.fil_top i hi, N.fil_top i hi]
    ext ⟨x, y⟩
    simp
  fil_bot i hi := by
    rw [M.fil_bot i hi, N.fil_bot i hi]
    ext ⟨x, y⟩
    simp
  phi := directSumPhi M N
  phi_step i z := Prod.ext (M.phi_step i ⟨z.1.1, z.2.1⟩) (N.phi_step i ⟨z.1.2, z.2.2⟩)
  strong_divisibility := by
    rintro ⟨m, n⟩
    let S : Submodule O₀ (M.carrier × N.carrier) :=
      Submodule.span O₀ {z | ∃ (i : ℤ) (x : (M.fil i).prod (N.fil i)), directSumPhi M N i x = z}
    change (m, n) ∈ S
    have hm_left : (m, (0 : N.carrier)) ∈ S := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (M.strong_divisibility m)
      · rintro _ ⟨i, x, rfl⟩
        refine Submodule.subset_span ⟨i, ⟨(x.1, 0), ⟨x.2, (N.fil i).zero_mem⟩⟩, ?_⟩
        change (M.phi i x, N.phi i 0) = (M.phi i x, 0)
        rw [map_zero]
      · exact S.zero_mem
      · intro x₁ x₂ _ _ h₁ h₂
        simpa using S.add_mem h₁ h₂
      · intro r x₁ _ h₁
        simpa using S.smul_mem r h₁
    have hn_right : ((0 : M.carrier), n) ∈ S := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ (N.strong_divisibility n)
      · rintro _ ⟨i, y, rfl⟩
        refine Submodule.subset_span ⟨i, ⟨(0, y.1), ⟨(M.fil i).zero_mem, y.2⟩⟩, ?_⟩
        change (M.phi i 0, N.phi i y) = (0, N.phi i y)
        rw [map_zero]
      · exact S.zero_mem
      · intro y₁ y₂ _ _ h₁ h₂
        simpa using S.add_mem h₁ h₂
      · intro r y₁ _ h₁
        simpa using S.smul_mem r h₁
    simpa using S.add_mem hm_left hn_right

/-- Frobenius map at degree $i$ for `rankOneModPFLModule`. -/
@[expose] def rankOneModPPhi (k : Type u) [Field k] (r : ℤ) (u : kˣ) (i : ℤ) :
    Submodule.stepZFiltration k k r i →ₛₗ[((RingEquiv.refl k : k ≃+* k) : k →+* k)] k where
  toFun x := if i = r then (u : k) * x.1 else 0
  map_add' x y := by
    split_ifs
    · exact mul_add (u : k) x.1 y.1
    · simp
  map_smul' c x := by
    split_ifs
    · change (u : k) * (c * x.1) = c * ((u : k) * x.1)
      ring
    · simp

/-- Rank-one mod-$p$ Fontaine–Laffaille module $k\langle r; u \rangle$ over a field $k$ (with
$p_0 = 0$ and $\sigma = \mathrm{id}_k$), concentrated in filtration degree $r \in [a, b]$ with
Frobenius eigenvalue $u \in k^\times$. -/
@[expose] def rankOneModPFLModule (k : Type u) [Field k] (a b r : ℤ)
    (har : a ≤ r) (hrb : r ≤ b) (u : kˣ) :
    FLModule k 0 (RingEquiv.refl k) a b where
  carrier := k
  torsion _ := ⟨1, by simp⟩
  fil := Submodule.stepZFiltration k k r
  fil_antitone := (Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration r).antitone
  fil_top i hi := Submodule.stepZFiltration_of_le (le_trans hi har)
  fil_bot i hi := Submodule.stepZFiltration_of_gt (lt_of_le_of_lt hrb hi)
  phi := rankOneModPPhi k r u
  phi_step i x := by
    rw [zero_smul]
    change (if i = r then (u : k) * x.1 else 0) = 0
    split_ifs with hir
    · have hx0 : x.1 = 0 := by
        have hgt : r < i + 1 := by omega
        have hmem : x.1 ∈ (⊥ : Submodule k k) := by
          rw [← Submodule.stepZFiltration_of_gt (K := k) (V := k) hgt]
          exact x.2
        exact (Submodule.mem_bot k).mp hmem
      rw [hx0, mul_zero]
    · rfl
  strong_divisibility y := by
    have hmem : (↑u⁻¹ : k) * y ∈ Submodule.stepZFiltration k k r r := by
      rw [Submodule.stepZFiltration_of_le le_rfl]
      trivial
    refine Submodule.subset_span ⟨r, ⟨(↑u⁻¹ : k) * y, hmem⟩, ?_⟩
    change (if r = r then (u : k) * ((↑u⁻¹ : k) * y) else 0) = y
    simp only [ite_true, ← mul_assoc, Units.mul_inv, one_mul]

/-- Frobenius map at degree $i$ for `rankOneZModPowFLModule`. -/
@[expose] def rankOneZModPowPhi (p m : ℕ) (r : ℤ) (i : ℤ) :
    Submodule.stepZFiltration (ZMod (p ^ m)) (ZMod (p ^ m)) r i →ₛₗ[
      ((RingEquiv.refl (ZMod (p ^ m)) : ZMod (p ^ m) ≃+* ZMod (p ^ m)) :
        ZMod (p ^ m) →+* ZMod (p ^ m))] ZMod (p ^ m) where
  toFun x := if i ≤ r then ((p : ZMod (p ^ m)) ^ (r - i).toNat) * x.1 else 0
  map_add' x y := by
    split_ifs
    · exact mul_add _ x.1 y.1
    · simp
  map_smul' c x := by
    split_ifs
    · change ((p : ZMod (p ^ m)) ^ (r - i).toNat) * (c * x.1) =
        c * (((p : ZMod (p ^ m)) ^ (r - i).toNat) * x.1)
      ring
    · simp

/-- Genuine $p^m$-torsion rank-one Tate Fontaine–Laffaille module
$(\mathbb{Z}/p^m\mathbb{Z})\langle r \rangle$ over $(\mathbb{Z}/p^m\mathbb{Z}, p, \mathrm{id})$
concentrated in Hodge–Tate filtration degree $r \in [a, b]$. -/
@[expose] def rankOneZModPowFLModule (p m : ℕ) [hp : Fact p.Prime] (_hm : 1 ≤ m)
    (a b r : ℤ) (har : a ≤ r) (hrb : r ≤ b) :
    FLModule (ZMod (p ^ m)) (p : ZMod (p ^ m)) (RingEquiv.refl (ZMod (p ^ m))) a b where
  carrier := ZMod (p ^ m)
  isNoetherian := by
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    infer_instance
  isArtinian := by
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    infer_instance
  torsion x := ⟨m, by
    have h0 : ((p : ZMod (p ^ m)) ^ m) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_smul]⟩
  fil := Submodule.stepZFiltration (ZMod (p ^ m)) (ZMod (p ^ m)) r
  fil_antitone := (Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration r).antitone
  fil_top i hi := Submodule.stepZFiltration_of_le (le_trans hi har)
  fil_bot i hi := Submodule.stepZFiltration_of_gt (lt_of_le_of_lt hrb hi)
  phi := rankOneZModPowPhi p m r
  phi_step i x := by
    change (if i ≤ r then ((p : ZMod (p ^ m)) ^ (r - i).toNat) * x.1 else 0) =
      (p : ZMod (p ^ m)) •
        (if i + 1 ≤ r then ((p : ZMod (p ^ m)) ^ (r - (i + 1)).toNat) * x.1 else 0)
    by_cases hi1 : i + 1 ≤ r
    · have hi : i ≤ r := by omega
      simp only [hi, hi1, ite_true]
      have hnat : (r - i).toNat = (r - (i + 1)).toNat + 1 := by omega
      rw [hnat, pow_succ', smul_eq_mul, mul_assoc]
    · simp only [hi1, ite_false, smul_zero]
      by_cases hi : i ≤ r
      · simp only [hi, ite_true]
        have hx0 : x.1 = 0 := by
          have hgt : r < i + 1 := by omega
          have hmem : x.1 ∈ (⊥ : Submodule (ZMod (p ^ m)) (ZMod (p ^ m))) := by
            rw [← Submodule.stepZFiltration_of_gt
              (K := ZMod (p ^ m)) (V := ZMod (p ^ m)) hgt]
            exact x.2
          exact (Submodule.mem_bot (ZMod (p ^ m))).mp hmem
        rw [hx0, mul_zero]
      · simp only [hi, ite_false]
  strong_divisibility y := by
    have hmem : y ∈ Submodule.stepZFiltration (ZMod (p ^ m)) (ZMod (p ^ m)) r r := by
      rw [Submodule.stepZFiltration_of_le le_rfl]
      trivial
    refine Submodule.subset_span ⟨r, ⟨y, hmem⟩, ?_⟩
    change (if r ≤ r then ((p : ZMod (p ^ m)) ^ (r - r).toNat) * y else 0) = y
    simp

/-- Every `rankOneZModPowFLModule` with $p$ prime and $m \ge 1$ has a nontrivial underlying module
carrier. -/
theorem nontrivial_rankOneZModPowFLModule (p m : ℕ) [hp : Fact p.Prime] (hm : 1 ≤ m)
    (a b r : ℤ) (har : a ≤ r) (hrb : r ≤ b) :
    Nontrivial (rankOneZModPowFLModule p m hm a b r har hrb).carrier := by
  have hgt : 1 < p ^ m := one_lt_pow₀ hp.out.one_lt (by omega)
  have : Fact (1 < p ^ m) := ⟨hgt⟩
  dsimp [rankOneZModPowFLModule]
  infer_instance

end ConcreteConstructions

end PaperLib.NumberTheory.FontaineLaffaille
