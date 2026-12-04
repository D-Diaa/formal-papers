module

public import Mathlib.LinearAlgebra.Charpoly.Basic

import PaperLib.LinearAlgebra.Charpoly.Cyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Simple Subspace Linear Maps and Prescribed-Characteristic-Polynomial Extensions

Given a submodule $K \le U$ of an $R$-module $U$, a linear map $T : K \to_R U$ is *simple*
(`Submodule.IsSimpleMap`) if no nonzero submodule $S \le K$ is $T$-invariant ($T(S) \le S$).
Simple subspace maps govern the recursive extension of partial linear operators to endomorphisms
with prescribed (especially irreducible) characteristic polynomials, following Ram, Arora–Ram–
Venkateswarlu, and Kishore–Mallick.

## Main declarations

- `Submodule.IsSimpleMap`, `Submodule.isSimpleMap_def`, `Submodule.isSimpleMap_iff_forall_mem`,
  `Submodule.isSimpleMap_iff_submodule`, `Submodule.isSimpleMap_iff_comap`: core definition and
  equivalent characterizations of simplicity for a linear map $T : K \to_R U$.
- `Submodule.isSimpleMap_bot`, `Submodule.IsSimpleMap.comp_inclusion`,
  `Submodule.isSimpleMap_map_linearEquiv_iff`, `Submodule.isSimpleMap_span_singleton_iff`:
  functoriality under restriction and linear equivalences, plus the one-dimensional criterion over
  division rings.
- `Submodule.simpleKer`, `Submodule.simpleKerMap`, `Submodule.isSimpleMap_iff_simpleKerMap`:
  the quotient-kernel reduction $K \xrightarrow{T} U \to U / K$ showing that $T$ is simple if and
  only if its restriction to $\ker(\pi_K \circ T) \to K$ is simple over any associative ring.
- `Submodule.isSimpleMap_comp_subtype_of_irreducible_charpoly`: every restriction of an
  endomorphism with irreducible characteristic polynomial to a proper subspace is simple.
- `Submodule.IsSimpleMap.exists_krylov_flag_basis`,
  `Submodule.IsSimpleMap.existsUnique_end_charpoly_eq`: inductive Krylov flag basis for a simple
  map on a hyperplane $H \le U$ and unconditional existence and uniqueness of an extension
  $B \in \mathrm{End}_F(U)$ with any prescribed monic characteristic polynomial of degree
  $\dim_F U$.
- `Submodule.addSpanSingletonEquiv`, `Submodule.extendAlong`, `Submodule.extendAlongEquiv`:
  canonical direct-sum parameterization of one-step linear extensions from $R_0$ to
  $R_0 \oplus F v$.
- `Submodule.IsSimpleMap.card_not_isSimpleMap_extendAlong`,
  `Submodule.IsSimpleMap.card_isSimpleMap_extendAlong`,
  `Submodule.IsSimpleMap.card_isSimpleMap_extensions`: Arora–Ram–Venkateswarlu exact count
  $q^m - q^{r+1}$ of simple one-step extensions over a finite field $\mathbb{F}_q$.
- `Submodule.IsSimpleMap.exists_isSimpleMap_extendAlong_sub_notMem`,
  `Submodule.IsSimpleMap.exists_isSimpleMap_extension_sub_notMem`: binary hyperplane
  affine-avoidance extension lemma over $\mathbb{F}_2$.
- `Submodule.IsSimpleMap.card_end_charpoly_eq_and_comp_subtype_eq`,
  `Module.End.card_charpoly_eq_of_irreducible`, `Submodule.card_isSimpleMap`: Ram's exact count
  of irreducible-characteristic-polynomial extensions, conjugacy-class cardinality, and exact
  enumeration of all simple maps $K \to_F U$.
- `Submodule.zmodTwoProdLine`, `Submodule.isSimpleMap_zmodTwoProd_shift`,
  `Submodule.not_isSimpleMap_zmodTwoProd_subtype`, `Submodule.card_isSimpleMap_zmodTwoProdLine`:
  concrete positive, negative, and counting witnesses on $\mathbb{F}_2 \times \mathbb{F}_2$.
-/

public section


open PaperLib
open Polynomial

namespace Submodule

/-! ### Core definition and basic properties over semirings -/

section Semiring

variable {R U U' : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
  [AddCommMonoid U'] [Module R U']

private lemma map_ne_bot_of_injective {f : U →ₗ[R] U'} (hf : Function.Injective f)
    {S : Submodule R U} (hS : S ≠ ⊥) : S.map f ≠ ⊥ := by
  intro hbot
  apply hS
  rw [eq_bot_iff]
  intro x hx
  have hx0 : f x ∈ (⊥ : Submodule R U') := hbot ▸ ⟨x, hx, rfl⟩
  exact (Submodule.mem_bot R).mpr (hf (by simpa using (Submodule.mem_bot R).mp hx0))

/-- A linear map $T : K \to_R U$ from a submodule $K \le U$ into $U$ is *simple* if no nonzero
submodule $S \le K$ is $T$-invariant, i.e., $T(S) \le S$ forces $S = \bot$. -/
def IsSimpleMap (K : Submodule R U) (T : K →ₗ[R] U) : Prop :=
  ∀ S : Submodule R K, S ≠ ⊥ → ¬ S.map T ≤ S.map K.subtype

/-- Definitional unfolding of `Submodule.IsSimpleMap`. -/
theorem isSimpleMap_def (K : Submodule R U) (T : K →ₗ[R] U) :
    K.IsSimpleMap T ↔ ∀ S : Submodule R K, S ≠ ⊥ → ¬ S.map T ≤ S.map K.subtype := by rfl

/-- Pointwise membership characterization of `Submodule.IsSimpleMap`. -/
@[grind =]
theorem isSimpleMap_iff_forall_mem {K : Submodule R U} {T : K →ₗ[R] U} :
    K.IsSimpleMap T ↔ ∀ S : Submodule R K, S ≠ ⊥ → ¬ ∀ x ∈ S, T x ∈ S.map K.subtype := by
  rw [isSimpleMap_def]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ not_congr ?_
  exact Submodule.map_le_iff_le_comap

/-- Ambient-submodule characterization of `Submodule.IsSimpleMap`: no nonzero submodule $S \le K$
of $U$ satisfies $T(S) \le S$. -/
theorem isSimpleMap_iff_submodule {K : Submodule R U} {T : K →ₗ[R] U} :
    K.IsSimpleMap T ↔
      ∀ S : Submodule R U, S ≠ ⊥ → (hSK : S ≤ K) →
        ¬ ∀ (x : U) (hx : x ∈ S), T ⟨x, hSK hx⟩ ∈ S := by
  rw [isSimpleMap_iff_forall_mem]
  constructor
  · intro h S hS hSK hinv
    let S' : Submodule R K := S.comap K.subtype
    have hmap : S'.map K.subtype = S := by
      rw [Submodule.map_comap_eq_self]
      simpa using hSK
    have hS'ne : S' ≠ ⊥ := fun hbot ↦ hS (by rw [← hmap, hbot, Submodule.map_bot])
    refine h S' hS'ne fun x hx ↦ ?_
    rw [hmap]
    exact hinv x.1 hx
  · intro h S hS hinv
    refine h (S.map K.subtype) (map_ne_bot_of_injective K.injective_subtype hS)
      (Submodule.map_subtype_le K S) fun x hx ↦ ?_
    rcases hx with ⟨y, hy, rfl⟩
    exact hinv y hy

/-- Comap-style ambient-submodule characterization of `Submodule.IsSimpleMap`. -/
theorem isSimpleMap_iff_comap {K : Submodule R U} {T : K →ₗ[R] U} :
    K.IsSimpleMap T ↔
      ∀ S : Submodule R U, S ≠ ⊥ → S ≤ K → ¬ ∀ x : K, (x : U) ∈ S → T x ∈ S := by
  rw [isSimpleMap_iff_submodule]
  exact ⟨fun h S hS hSK hinv ↦ h S hS hSK fun x hx ↦ hinv ⟨x, hSK hx⟩ hx,
    fun h S hS hSK hinv ↦ h S hS hSK fun x hx ↦ hinv x.1 hx⟩

/-- If $T : K \to_R U$ is simple and $S \le K$ satisfies $T(S) \le S$, then $S = \bot$. -/
theorem IsSimpleMap.eq_bot_of_map_le {K : Submodule R U} {T : K →ₗ[R] U} (hT : K.IsSimpleMap T)
    {S : Submodule R K} (hS : S.map T ≤ S.map K.subtype) : S = ⊥ :=
  by_contra fun hne ↦ (isSimpleMap_def K T).mp hT S hne hS

/-- If $T : K \to_R U$ is simple and an ambient submodule $S \le K$ is $T$-invariant, then
$S = \bot$. -/
theorem IsSimpleMap.eq_bot_of_le {K : Submodule R U} {T : K →ₗ[R] U} (hT : K.IsSimpleMap T)
    {S : Submodule R U} (hSK : S ≤ K) (hinv : ∀ (x : U) (hx : x ∈ S), T ⟨x, hSK hx⟩ ∈ S) :
    S = ⊥ :=
  by_contra fun hne ↦ isSimpleMap_iff_submodule.mp hT S hne hSK hinv

/-- Every linear map from the zero submodule $\bot \le U$ into $U$ is simple. -/
@[simp]
theorem isSimpleMap_bot (T : (⊥ : Submodule R U) →ₗ[R] U) :
    (⊥ : Submodule R U).IsSimpleMap T := by
  rw [isSimpleMap_def]
  intro S hS
  exact (hS (Subsingleton.elim S ⊥)).elim

/-- Restricting a simple linear map $T : K_2 \to_R U$ to a smaller submodule $K_1 \le K_2$ yields
a simple linear map. -/
theorem IsSimpleMap.comp_inclusion {K₁ K₂ : Submodule R U} (h : K₁ ≤ K₂) {T : K₂ →ₗ[R] U}
    (hT : K₂.IsSimpleMap T) :
    K₁.IsSimpleMap (T.comp (Submodule.inclusion h)) := by
  rw [isSimpleMap_iff_submodule]
  intro S hS hSK₁ hinv
  exact isSimpleMap_iff_submodule.mp hT S hS (hSK₁.trans h) fun x hx ↦ hinv x hx

/-- Transport of `Submodule.IsSimpleMap` across a submodule equality $K_1 = K_2$. -/
theorem IsSimpleMap.of_eq {K₁ K₂ : Submodule R U} (h : K₁ = K₂) {T : K₂ →ₗ[R] U}
    (hT : K₂.IsSimpleMap T) :
    K₁.IsSimpleMap (T.comp (LinearEquiv.ofEq K₁ K₂ h).toLinearMap) := by
  subst h
  simpa using hT

/-- Conjugation by a linear equivalence $e : U \simeq_R U'$ preserves simplicity of subspace
maps. -/
theorem isSimpleMap_map_linearEquiv_iff (e : U ≃ₗ[R] U') (K : Submodule R U) (T : K →ₗ[R] U) :
    (K.map e.toLinearMap).IsSimpleMap
        ((e.toLinearMap.comp T).comp (e.submoduleMap K).symm.toLinearMap) ↔
      K.IsSimpleMap T := by
  rw [isSimpleMap_iff_submodule, isSimpleMap_iff_submodule]
  constructor
  · intro h S hS hSK hinv
    refine h (S.map e.toLinearMap) (map_ne_bot_of_injective e.injective hS)
      (Submodule.map_mono hSK) fun y hy ↦ ?_
    rcases hy with ⟨x, hx, rfl⟩
    have hsymm : (e.submoduleMap K).symm ⟨e x, Submodule.map_mono hSK ⟨x, hx, rfl⟩⟩ =
        ⟨x, hSK hx⟩ :=
      (e.submoduleMap K).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    change e (T ((e.submoduleMap K).symm ⟨e x, Submodule.map_mono hSK ⟨x, hx, rfl⟩⟩)) ∈
      S.map e.toLinearMap
    rw [hsymm]
    exact ⟨T ⟨x, hSK hx⟩, hinv x hx, rfl⟩
  · intro h S' hS' hS'K hinv
    have hSK : S'.map e.symm.toLinearMap ≤ K := by
      rintro _ ⟨y, hy, rfl⟩
      rcases hS'K hy with ⟨x, hx, hxy⟩
      simpa [← hxy] using hx
    refine h (S'.map e.symm.toLinearMap) (map_ne_bot_of_injective e.symm.injective hS')
      hSK fun x hx ↦ ?_
    have hex : e x ∈ S' := by rcases hx with ⟨y, hy, rfl⟩; simpa using hy
    have hsymm : (e.submoduleMap K).symm ⟨e x, hS'K hex⟩ = ⟨x, hSK hx⟩ :=
      (e.submoduleMap K).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    have hmem : e (T ⟨x, hSK hx⟩) ∈ S' := by simpa [hsymm] using hinv (e x) hex
    exact ⟨e (T ⟨x, hSK hx⟩), hmem, by simp⟩

/-- A linear map $T : K \to_R U$ on a nonzero submodule $K$ whose range lies in $K$ is not
simple. -/
theorem not_isSimpleMap_of_range_le {K : Submodule R U} {T : K →ₗ[R] U} (hK : K ≠ ⊥)
    (hrange : LinearMap.range T ≤ K) : ¬ K.IsSimpleMap T := by
  rw [isSimpleMap_iff_submodule]
  push Not
  exact ⟨K, hK, le_rfl, fun x hx ↦ hrange ⟨⟨x, hx⟩, rfl⟩⟩

/-- If a nonzero $x \in K$ satisfies $T(x) \in R \cdot x$, then $T$ is not simple. -/
theorem not_isSimpleMap_of_apply_mem_span {K : Submodule R U} {T : K →ₗ[R] U} {x : K}
    (hx : x ≠ 0) (hTx : T x ∈ R ∙ (x : U)) : ¬ K.IsSimpleMap T := by
  rw [isSimpleMap_iff_submodule]
  push Not
  refine ⟨R ∙ (x : U), ?_, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2), ?_⟩
  · intro hbot
    exact hx (Subtype.ext ((Submodule.mem_bot R).mp
      (hbot ▸ Submodule.mem_span_singleton_self (x : U))))
  · intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    have hsub : (⟨r • (x : U), Submodule.smul_mem K r x.2⟩ : K) = r • x := rfl
    rw [hsub, map_smul]
    exact Submodule.smul_mem _ r hTx

/-- If a nonzero $x \in K$ lies in $\ker(T)$, then $T$ is not simple. -/
theorem not_isSimpleMap_of_apply_eq_zero {K : Submodule R U} {T : K →ₗ[R] U} {x : K}
    (hx : x ≠ 0) (hTx : T x = 0) : ¬ K.IsSimpleMap T :=
  not_isSimpleMap_of_apply_mem_span hx (hTx.symm ▸ zero_mem _)

/-- If a nonzero $x \in K$ is fixed by $T$ ($T(x) = x$), then $T$ is not simple. -/
theorem not_isSimpleMap_of_apply_eq_self {K : Submodule R U} {T : K →ₗ[R] U} {x : K}
    (hx : x ≠ 0) (hTx : T x = x) : ¬ K.IsSimpleMap T :=
  not_isSimpleMap_of_apply_mem_span hx (hTx.symm ▸ Submodule.mem_span_singleton_self (x : U))

end Semiring

/-! ### Quotient-kernel reduction over rings and one-dimensional criterion over division rings -/

section Ring

variable {R U : Type*} [Ring R] [AddCommGroup U] [Module R U]

/-- The pullback kernel $\ker(\pi_K \circ T) = \{x \in K \mid T(x) \in K\}$ of a subspace linear
map $T : K \to_R U$. -/
def simpleKer (K : Submodule R U) (T : K →ₗ[R] U) : Submodule R K :=
  LinearMap.ker (K.mkQ.comp T)

/-- Definitional unfolding of `Submodule.simpleKer`. -/
theorem simpleKer_def (K : Submodule R U) (T : K →ₗ[R] U) :
    K.simpleKer T = LinearMap.ker (K.mkQ.comp T) := by rfl

/-- Membership in `K.simpleKer T` is equivalent to $T(x) \in K$. -/
@[simp, grind =]
theorem mem_simpleKer_iff {K : Submodule R U} {T : K →ₗ[R] U} {x : K} :
    x ∈ K.simpleKer T ↔ T x ∈ K := by
  rw [simpleKer_def, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

/-- The induced restriction $T_{\ker} : \ker(\pi_K \circ T) \to_R K$ sending $x \in K$ with
$T(x) \in K$ to $T(x) \in K$. -/
def simpleKerMap (K : Submodule R U) (T : K →ₗ[R] U) : K.simpleKer T →ₗ[R] K where
  toFun x := ⟨T x.1, mem_simpleKer_iff.mp x.2⟩
  map_add' x y := Subtype.ext (map_add T x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul T r x.1)

/-- Definitional unfolding of `Submodule.simpleKerMap`. -/
theorem simpleKerMap_def (K : Submodule R U) (T : K →ₗ[R] U) (x : K.simpleKer T) :
    K.simpleKerMap T x = ⟨T x.1, mem_simpleKer_iff.mp x.2⟩ := by rfl

/-- Coercing `K.simpleKerMap T x` back to the ambient module $U$ recovers $T(x)$. -/
@[simp, grind =]
theorem coe_simpleKerMap_apply (K : Submodule R U) (T : K →ₗ[R] U) (x : K.simpleKer T) :
    ((K.simpleKerMap T x : K) : U) = T x.1 := by rfl

/-- Quotient-kernel reduction: over any associative ring $R$, a linear map $T : K \to_R U$ is simple
if and only if its induced restriction `K.simpleKerMap T` from `K.simpleKer T` into $K$ is
simple. -/
theorem isSimpleMap_iff_simpleKerMap (K : Submodule R U) (T : K →ₗ[R] U) :
    K.IsSimpleMap T ↔ (K.simpleKer T).IsSimpleMap (K.simpleKerMap T) := by
  constructor
  · intro hT
    rw [isSimpleMap_iff_submodule]
    intro S hS hSK hinv
    refine (isSimpleMap_iff_forall_mem.mp hT) S hS fun x hx ↦
      ⟨K.simpleKerMap T ⟨x, hSK hx⟩, hinv x hx, rfl⟩
  · intro hKer
    rw [isSimpleMap_iff_forall_mem]
    intro S hS hinv
    have hSle : S ≤ K.simpleKer T := fun x hx ↦
      mem_simpleKer_iff.mpr (Submodule.map_subtype_le K S (hinv x hx))
    refine isSimpleMap_iff_submodule.mp hKer S hS hSle fun x hx ↦ ?_
    rcases hinv x hx with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx.symm : K.simpleKerMap T ⟨x, hSle hx⟩ = y) ▸ hy

end Ring

section DivisionRing

variable {F U : Type*} [DivisionRing F] [AddCommGroup U] [Module F U]

/-- Over a division ring $F$, a linear map $T : F \cdot v \to_F U$ on a nonzero line $F \cdot v$ is
simple if and only if $T(v) \notin F \cdot v$. -/
theorem isSimpleMap_span_singleton_iff {v : U} (hv : v ≠ 0) (T : (F ∙ v) →ₗ[F] U) :
    (F ∙ v).IsSimpleMap T ↔ T ⟨v, Submodule.mem_span_singleton_self v⟩ ∉ F ∙ v := by
  constructor
  · intro hT hmem
    exact not_isSimpleMap_of_apply_mem_span (x := ⟨v, Submodule.mem_span_singleton_self v⟩)
      (fun h0 ↦ hv (congr_arg Subtype.val h0)) hmem hT
  · intro hnot
    rw [isSimpleMap_iff_submodule]
    intro S hS hSle hinv
    obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    rcases Submodule.mem_span_singleton.mp (hSle hwS) with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun hc0 ↦ hw0 (by simp [hc0])
    have hvS : v ∈ S := by
      have hsmul := Submodule.smul_mem S c⁻¹ hwS
      rwa [inv_smul_smul₀ hc] at hsmul
    exact hnot (hSle (hinv v hvS))

end DivisionRing

/-! ### Irreducible endomorphisms and hyperplane Krylov flag bases over fields -/

section Field

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]

private lemma eq_bot_of_finrank_eq_zero [FiniteDimensional F U] {S : Submodule F U}
    (h : Module.finrank F S = 0) : S = ⊥ := by
  have : Subsingleton S := Module.finrank_zero_iff.mp h
  rw [eq_bot_iff]
  intro x hx
  exact (Submodule.mem_bot F).mpr (congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : S) 0))

private lemma finrank_sup_span_singleton_of_notMem [FiniteDimensional F U] {K : Submodule F U}
    {v : U} (hv : v ∉ K) : Module.finrank F (↥(K ⊔ (F ∙ v))) = Module.finrank F K + 1 := by
  have hdisj : K ⊓ (F ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨hu1, hu2⟩
    rcases Submodule.mem_span_singleton.mp hu2 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have h := Submodule.smul_mem K c⁻¹ hu1
      rw [inv_smul_smul₀ hc] at h
      exact hv h
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq K (F ∙ v)
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ zero_mem K)
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod
  exact hmod

private lemma sup_span_singleton_eq_of_finrank_eq_succ [FiniteDimensional F U]
    {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    (hdimU : Module.finrank F U₀ = Module.finrank F R₀ + 1)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) :
    R₀ ⊔ (F ∙ v) = U₀ := by
  have hle : R₀ ⊔ (F ∙ v) ≤ U₀ :=
    sup_le hRU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_sup_span_singleton_of_notMem hvR).trans hdimU.symm)

/-- Over a field $F$ in finite dimension, if $B \in \mathrm{End}_F(U)$ has irreducible
characteristic polynomial, then the restriction of $B$ to any proper subspace $K \neq \top$ is
simple. -/
theorem isSimpleMap_comp_subtype_of_irreducible_charpoly [FiniteDimensional F U]
    {B : Module.End F U} (hB : Irreducible B.charpoly) {K : Submodule F U} (hK : K ≠ ⊤) :
    K.IsSimpleMap (B.comp K.subtype) := by
  rw [isSimpleMap_iff_submodule]
  intro S hS hSK hinv
  have hSinv : S ≤ S.comap B := fun x hx ↦ hinv x hx
  have hfac := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ S B hSinv
  rcases hB.isUnit_or_isUnit hfac with hu₁ | hu₂
  · have hdeg : Module.finrank F S = 0 := by
      simpa [LinearMap.charpoly_natDegree] using Polynomial.natDegree_eq_zero_of_isUnit hu₁
    exact hS (eq_bot_of_finrank_eq_zero hdeg)
  · have hdeg : Module.finrank F (U ⧸ S) = 0 := by
      simpa [LinearMap.charpoly_natDegree] using Polynomial.natDegree_eq_zero_of_isUnit hu₂
    have : Subsingleton (U ⧸ S) := Module.finrank_zero_iff.mp hdeg
    have hStop : S = ⊤ := eq_top_iff.mpr fun x _ ↦
      (Submodule.Quotient.mk_eq_zero S).mp (Subsingleton.elim (Submodule.Quotient.mk x) 0)
    exact hK (top_le_iff.mp (hStop ▸ hSK))

/-- Inductive Krylov flag basis for a simple linear map $T : H \to_F U$ on a hyperplane $H \le U$
of a finite-dimensional vector space $U$ with $\dim_F U = d + 1$ and $\dim_F H = d$: there exists
a basis $b = (b_0, \dots, b_d)$ of $U$ with $b_0, \dots, b_{d-1} \in H$ and $T(b_j) = b_{j+1}$ for
all $0 \le j < d$. -/
theorem IsSimpleMap.exists_krylov_flag_basis :
    ∀ (d : ℕ) {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      {H : Submodule F U}, Module.finrank F U = d + 1 → Module.finrank F H = d →
      ∀ {T : H →ₗ[F] U}, H.IsSimpleMap T →
      ∃ b : Module.Basis (Fin (d + 1)) F U,
        ∃ hbH : ∀ j : Fin d, b j.castSucc ∈ H,
          ∀ j : Fin d, T ⟨b j.castSucc, hbH j⟩ = b j.succ
  | 0, U, _, _, _, H, hU, _, T, _ =>
    ⟨(Module.finBasis F U).reindex (finCongr hU), fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | d + 1, U, _, _, _, H, hU, hH, T, hT => by
    have hHne : H ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hH; omega
    have hquot : Module.finrank F (U ⧸ H) = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank H; omega
    let φ : H →ₗ[F] U ⧸ H := H.mkQ.comp T
    have hφne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ by
      refine not_isSimpleMap_of_range_le hHne ?_ hT
      rintro _ ⟨x, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero H).mp ((Submodule.mem_bot F).mp (hbot ▸ ⟨x, rfl⟩))
    have hrange_pos : 0 < Module.finrank F (LinearMap.range φ) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr (by
        obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hφne
        exact ⟨⟨y, hy⟩, fun h ↦ hy0 (congr_arg Subtype.val h)⟩)
    have hrange_le : Module.finrank F (LinearMap.range φ) ≤ 1 := by
      simpa [hquot] using Submodule.finrank_le (LinearMap.range φ)
    have hker_dim : Module.finrank F (H.simpleKer T) = d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hker_eq : LinearMap.ker φ = H.simpleKer T := rfl
      rw [hker_eq, hH] at hrn
      omega
    obtain ⟨bH, hbK, hshiftH⟩ := IsSimpleMap.exists_krylov_flag_basis d hH hker_dim
      ((isSimpleMap_iff_simpleKerMap H T).mp hT)
    let v : Fin (d + 2) → U :=
      Fin.lastCases (T (bH (Fin.last d))) (fun j : Fin (d + 1) ↦ (bH j : U))
    have hv_castSucc : ∀ j : Fin (d + 1), v j.castSucc = (bH j : U) := fun j ↦
      Fin.lastCases_castSucc j
    have hv_last : v (Fin.last (d + 1)) = T (bH (Fin.last d)) := Fin.lastCases_last
    have hTlast_notMem : T (bH (Fin.last d)) ∉ H := fun hmem ↦ by
      have htop : H.simpleKer T = ⊤ := by
        rw [eq_top_iff, ← bH.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Fin.lastCases (mem_simpleKer_iff.mpr hmem) (fun k ↦ hbK k) j
      have hdim_top : Module.finrank F (H.simpleKer T) = d + 1 := by rw [htop, finrank_top, hH]
      omega
    have hspan_top : ⊤ ≤ Submodule.span F (Set.range v) := by
      have hHle : H ≤ Submodule.span F (Set.range v) := by
        intro x hx
        have hmap := Submodule.mem_map_of_mem (f := H.subtype)
          (show (⟨x, hx⟩ : H) ∈ Submodule.span F (Set.range bH) by rw [bH.span_eq]; trivial)
        rw [Submodule.map_span] at hmap
        exact Submodule.span_mono
          (by rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j.castSucc, hv_castSucc j⟩) hmap
      have hHlt : H < Submodule.span F (Set.range v) :=
        lt_of_le_of_ne hHle fun hEq ↦ hTlast_notMem
          ((SetLike.ext_iff.mp hEq _).mpr (Submodule.subset_span ⟨Fin.last (d + 1), hv_last⟩))
      have hdim_gt := Submodule.finrank_lt_finrank_of_lt hHlt
      have hdim_le := Submodule.finrank_le (Submodule.span F (Set.range v))
      exact (Submodule.eq_top_of_finrank_eq (by omega)).symm.le
    let b : Module.Basis (Fin (d + 2)) F U :=
      basisOfTopLeSpanOfCardEqFinrank v hspan_top (by rw [Fintype.card_fin, hU])
    have hb_apply : ∀ i : Fin (d + 2), b i = v i := fun i ↦
      congr_fun (coe_basisOfTopLeSpanOfCardEqFinrank v hspan_top _) i
    refine ⟨b, fun j ↦ by rw [hb_apply, hv_castSucc]; exact (bH j).2, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have harg : (⟨b (Fin.last d).castSucc,
          by rw [hb_apply, hv_castSucc]; exact (bH _).2⟩ : H) = bH (Fin.last d) :=
        Subtype.ext ((hb_apply _).trans (hv_castSucc _))
      rw [harg, hb_apply]
      simpa [Fin.succ_last] using hv_last.symm
    · have harg : (⟨b k.castSucc.castSucc,
          by rw [hb_apply, hv_castSucc]; exact (bH _).2⟩ : H) = bH k.castSucc :=
        Subtype.ext ((hb_apply _).trans (hv_castSucc _))
      rw [harg, hb_apply]
      have hstep := congr_arg Subtype.val (hshiftH k)
      rw [coe_simpleKerMap_apply] at hstep
      have hfin : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hfin, hv_castSucc]
      exact hstep

/-- Unconditional hyperplane companion uniqueness: over any field $F$ in finite dimension, if
$H \le U$ is a hyperplane ($\dim_F H + 1 = \dim_F U$), $T : H \to_F U$ is simple, and $g \in F[X]$
is any monic polynomial of degree $\dim_F U$, then there exists a unique endomorphism
$B \in \mathrm{End}_F(U)$ extending $T$ with characteristic polynomial $g$. -/
theorem IsSimpleMap.existsUnique_end_charpoly_eq [FiniteDimensional F U]
    {H : Submodule F U} (hH : Module.finrank F H + 1 = Module.finrank F U)
    {T : H →ₗ[F] U} (hT : H.IsSimpleMap T)
    {g : F[X]} (hg : g.Monic) (hdeg : g.natDegree = Module.finrank F U) :
    ∃! B : Module.End F U, B.comp H.subtype = T ∧ B.charpoly = g := by
  set d : ℕ := Module.finrank F H
  have hU : Module.finrank F U = d + 1 := hH.symm
  obtain ⟨b, hbH, hshiftT⟩ := hT.exists_krylov_flag_basis d hU rfl
  have hdeg' : g.natDegree = d + 1 := hdeg.trans hU
  have hH_span : Submodule.span F (Set.range fun j : Fin d ↦ (⟨b j.castSucc, hbH j⟩ : H)) = ⊤ := by
    have hli : LinearIndependent F (fun j : Fin d ↦ (⟨b j.castSucc, hbH j⟩ : H)) :=
      LinearIndependent.of_comp H.subtype
        (b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective d))
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin])
  let B₀ : Module.End F U := Matrix.toLin b b (Matrix.companion (d + 1) g)
  have hB₀_mat : LinearMap.toMatrix b b B₀ = Matrix.companion (d + 1) g :=
    LinearMap.toMatrix_toLin b b (Matrix.companion (d + 1) g)
  have hB₀_char : B₀.charpoly = g :=
    LinearMap.charpoly_eq_of_toMatrix_eq_companion b B₀ hg hdeg' hB₀_mat
  have hB₀_shift : ∀ j : Fin d, B₀ (b j.castSucc) = b j.succ := fun j ↦ by
    apply b.equivFun.injective
    rw [b.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b B₀, hB₀_mat]
    have hrepr : (b.repr (b j.castSucc) : Fin (d + 1) → F) = Pi.single j.castSucc 1 := by
      ext i
      rw [b.repr_self, Finsupp.single_apply, Pi.single_apply]
      simp only [eq_comm]
    rw [hrepr, Matrix.companion_mulVec_single_castSucc]
    ext i
    rw [b.equivFun_apply, b.repr_self, Finsupp.single_apply, Pi.single_apply]
    simp only [eq_comm]
  have hB₀_comp : B₀.comp H.subtype = T := by
    refine LinearMap.ext_on hH_span fun x hx ↦ ?_
    rcases hx with ⟨j, rfl⟩
    exact (hB₀_shift j).trans (hshiftT j).symm
  refine ⟨B₀, ⟨hB₀_comp, hB₀_char⟩, fun B ⟨hBT, hBg⟩ ↦ ?_⟩
  have hB_shift : ∀ j : Fin d, B (b j.castSucc) = b j.succ := fun j ↦
    (LinearMap.congr_fun hBT ⟨b j.castSucc, hbH j⟩).trans (hshiftT j)
  have hBg0 : aeval B g (b 0) = 0 := by
    rw [← hBg, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
  have hB_mat : LinearMap.toMatrix b b B = Matrix.companion (d + 1) g :=
    LinearMap.toMatrix_eq_companion_of_krylov b B hg hdeg' hB_shift hBg0
  exact (LinearMap.toMatrix b b).injective (hB_mat.trans hB₀_mat.symm)

/-! ### One-step linear extensions along a complementary line -/

private lemma bijective_addSpanSingleton {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀) :
    Function.Bijective
      ((Submodule.inclusion hRU).coprod (LinearMap.toSpanSingleton F U₀ ⟨v, hvU⟩)) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨r, c⟩ hrc
    rw [LinearMap.mem_ker] at hrc
    have hval : (r : U) + c • v = 0 := congr_arg Subtype.val hrc
    have hc : c = 0 := by
      by_contra hc0
      have hcv : c • v = -(r : U) := eq_neg_of_add_eq_zero_right hval
      have hv_mem := Submodule.smul_mem R₀ c⁻¹ (neg_mem r.2)
      rw [← hcv, inv_smul_smul₀ hc0] at hv_mem
      exact hvR hv_mem
    exact (Submodule.mem_bot F).mpr (Prod.ext (Subtype.ext (by simpa [hc] using hval)) hc)
  · intro u
    rcases Submodule.mem_sup.mp (hspan.symm ▸ u.2 : (u : U) ∈ R₀ ⊔ (F ∙ v)) with
      ⟨r, hr, y, hy, hry⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    exact ⟨(⟨r, hr⟩, c), Subtype.ext hry⟩

/-- Canonical direct-sum isomorphism $R_0 \times F \simeq_F U_0$ when $R_0 \le U_0$,
$v \in U_0 \setminus R_0$, and $R_0 \sqcup F \cdot v = U_0$. -/
noncomputable def addSpanSingletonEquiv {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀) :
    (R₀ × F) ≃ₗ[F] U₀ :=
  LinearEquiv.ofBijective
    ((Submodule.inclusion hRU).coprod (LinearMap.toSpanSingleton F U₀ ⟨v, hvU⟩))
    (bijective_addSpanSingleton hRU hvU hvR hspan)

/-- Definitional expansion of the underlying linear map of `Submodule.addSpanSingletonEquiv`. -/
theorem addSpanSingletonEquiv_def {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀) :
    (addSpanSingletonEquiv hRU hvU hvR hspan).toLinearMap =
      (Submodule.inclusion hRU).coprod (LinearMap.toSpanSingleton F U₀ ⟨v, hvU⟩) := by rfl

/-- Evaluating `addSpanSingletonEquiv` at $(r, c)$ yields $r + c \cdot v \in U_0$. -/
@[simp, grind =]
theorem addSpanSingletonEquiv_apply {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀) (r : R₀) (c : F) :
    (addSpanSingletonEquiv hRU hvU hvR hspan (r, c) : U) = (r : U) + c • v := by rfl

/-- `addSpanSingletonEquiv.symm` sends `Submodule.inclusion hRU r` to $(r, 0)$. -/
@[simp, grind =]
theorem addSpanSingletonEquiv_symm_inclusion {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀) (r : R₀) :
    (addSpanSingletonEquiv hRU hvU hvR hspan).symm (Submodule.inclusion hRU r) = (r, 0) :=
  (addSpanSingletonEquiv hRU hvU hvR hspan).injective (by
    rw [LinearEquiv.apply_symm_apply]; exact Subtype.ext (by simp))

/-- `addSpanSingletonEquiv.symm` sends $\langle v, hvU \rangle$ to $(0, 1)$. -/
@[simp, grind =]
theorem addSpanSingletonEquiv_symm_self {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀) :
    (addSpanSingletonEquiv hRU hvU hvR hspan).symm ⟨v, hvU⟩ = (0, 1) :=
  (addSpanSingletonEquiv hRU hvU hvR hspan).injective (by
    rw [LinearEquiv.apply_symm_apply]; exact Subtype.ext (by simp))

/-- One-step linear extension of $S : R_0 \to_F U$ to $U_0 = R_0 \sqcup F \cdot v$ sending
$v \mapsto x$. -/
noncomputable def extendAlong {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (x : U) : U₀ →ₗ[F] U :=
  (S.coprod (LinearMap.toSpanSingleton F U x)).comp
    (addSpanSingletonEquiv hRU hvU hvR hspan).symm.toLinearMap

/-- Definitional unfolding of `Submodule.extendAlong`. -/
theorem extendAlong_def {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (x : U) :
    extendAlong hRU hvU hvR hspan S x =
      (S.coprod (LinearMap.toSpanSingleton F U x)).comp
        (addSpanSingletonEquiv hRU hvU hvR hspan).symm.toLinearMap := by rfl

/-- `extendAlong` restricts to $S$ on $R_0$. -/
@[simp, grind =]
theorem extendAlong_comp_inclusion {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (x : U) :
    (extendAlong hRU hvU hvR hspan S x).comp (Submodule.inclusion hRU) = S := by
  ext r; simp [extendAlong_def]

/-- Evaluating `extendAlong ... S x` on `Submodule.inclusion hRU r` gives $S(r)$. -/
@[simp]
theorem extendAlong_inclusion {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (x : U) (r : R₀) :
    extendAlong hRU hvU hvR hspan S x (Submodule.inclusion hRU r) = S r :=
  LinearMap.congr_fun (extendAlong_comp_inclusion hRU hvU hvR hspan S x) r

/-- Evaluating `extendAlong ... S x` at $v$ gives $x$. -/
@[simp, grind =]
theorem extendAlong_self {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (x : U) :
    extendAlong hRU hvU hvR hspan S x ⟨v, hvU⟩ = x := by
  simp [extendAlong_def]

/-- Evaluating `extendAlong ... S x` at $r + c \cdot v$ gives $S(r) + c \cdot x$. -/
@[simp]
theorem extendAlong_add_smul {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (x : U) (r : R₀) (c : F) :
    extendAlong hRU hvU hvR hspan S x (addSpanSingletonEquiv hRU hvU hvR hspan (r, c)) =
      S r + c • x := by
  simp [extendAlong_def]

/-- Bijection between vectors $x \in U$ and linear extensions $S' : U_0 \to_F U$ of $S$ along
$U_0 = R_0 \sqcup F \cdot v$. -/
noncomputable def extendAlongEquiv {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) :
    U ≃ {S' : U₀ →ₗ[F] U // S'.comp (Submodule.inclusion hRU) = S} where
  toFun x := ⟨extendAlong hRU hvU hvR hspan S x, extendAlong_comp_inclusion hRU hvU hvR hspan S x⟩
  invFun S' := S'.1 ⟨v, hvU⟩
  left_inv x := extendAlong_self hRU hvU hvR hspan S x
  right_inv S' := by
    apply Subtype.ext
    ext u
    obtain ⟨⟨r, c⟩, rfl⟩ := (addSpanSingletonEquiv hRU hvU hvR hspan).surjective u
    rw [extendAlong_add_smul]
    have hu : addSpanSingletonEquiv hRU hvU hvR hspan (r, c) =
        Submodule.inclusion hRU r + c • (⟨v, hvU⟩ : U₀) := Subtype.ext (by simp)
    rw [hu, map_add, map_smul]
    have hr := LinearMap.congr_fun S'.2 r
    simpa using congr_arg (· + c • S'.1 ⟨v, hvU⟩) hr.symm

/-- Definitional unfolding of `Submodule.extendAlongEquiv`. -/
theorem extendAlongEquiv_def {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (x : U) :
    (extendAlongEquiv hRU hvU hvR hspan S x : U₀ →ₗ[F] U) =
      extendAlong hRU hvU hvR hspan S x := by rfl

/-- Evaluating the inverse of `extendAlongEquiv` evaluates the extension at $v$. -/
@[simp, grind =]
theorem extendAlongEquiv_symm_apply {R₀ U₀ : Submodule F U} (hRU : R₀ ≤ U₀)
    {v : U} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    (S : R₀ →ₗ[F] U) (S' : {S' : U₀ →ₗ[F] U // S'.comp (Submodule.inclusion hRU) = S}) :
    (extendAlongEquiv hRU hvU hvR hspan S).symm S' = S'.1 ⟨v, hvU⟩ := by rfl

end Field

/-! ### Arora–Ram–Venkateswarlu extension counting and binary affine avoidance over finite fields -/

section FiniteField

variable {F : Type*} [Field F] [Finite F]

private lemma card_subtype_add_card_not {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} + Nat.card {x : α // ¬ P x} = Nat.card α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le P)

private lemma card_sigma_const {α : Type*} [Finite α] {β : α → Type*} [∀ a, Finite (β a)]
    {c : ℕ} (hc : ∀ a, Nat.card (β a) = c) :
    Nat.card (Σ a : α, β a) = Nat.card α * c := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
  have hcongr : ∀ a : α, Fintype.card (β a) = c := fun a ↦ by
    rw [← Nat.card_eq_fintype_card, hc a]
  simp [hcongr]

omit [Finite F] in
private lemma finite_linearMap_of_finite {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [Finite V₁] [AddCommGroup V₂] [Module F V₂] [Finite V₂] : Finite (V₁ →ₗ[F] V₂) :=
  Finite.of_injective (DFunLike.coe : (V₁ →ₗ[F] V₂) → (V₁ → V₂)) DFunLike.coe_injective

omit [Finite F] in
private lemma isSimpleMap_of_simpleKer_le_range_inclusion {W : Type*} [AddCommGroup W] [Module F W]
    {R₀ U₀ : Submodule F W} (hRU : R₀ ≤ U₀) {S : R₀ →ₗ[F] W} (hS : R₀.IsSimpleMap S)
    {T : U₀ →ₗ[F] W} (hTcomp : T.comp (Submodule.inclusion hRU) = S)
    (hker : U₀.simpleKer T ≤ LinearMap.range (Submodule.inclusion hRU)) :
    U₀.IsSimpleMap T := by
  rw [isSimpleMap_iff_simpleKerMap, isSimpleMap_iff_submodule]
  intro M hM hMker hMinv
  have hM'le : M.map U₀.subtype ≤ R₀ := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hker (hMker hu) with ⟨r, hr⟩
    simp [← congr_arg Subtype.val hr]
  refine isSimpleMap_iff_submodule.mp hS (M.map U₀.subtype)
    (map_ne_bot_of_injective U₀.injective_subtype hM) hM'le fun x hx ↦ ?_
  rcases hx with ⟨u, hu, rfl⟩
  have hTu : S ⟨(u : W), hM'le ⟨u, hu, rfl⟩⟩ = T u := by
    rw [← hTcomp, LinearMap.comp_apply]; rfl
  change S ⟨(u : W), hM'le ⟨u, hu, rfl⟩⟩ ∈ M.map U₀.subtype
  rw [hTu]
  exact ⟨U₀.simpleKerMap T ⟨u, hMker hu⟩, hMinv u hu, rfl⟩

omit [Finite F] in
/-- Coset reduction step for the Arora–Ram–Venkateswarlu strong induction: for any
$q \in \mathrm{im}(\pi_{U_0} \circ S)$ with $\pi_{U_0}(S(r_0)) = -q$, the nonsimple fiber
$\{x \in W \mid \pi_{U_0}(x) = q \wedge \neg\,\text{simple}(S_x)\}$ bijects onto the nonsimple
one-step extensions of $S|_K : K \to U_0$ along $K' = K \sqcup F \cdot (v + r_0) \le U_0$. -/
private lemma coset_fiber_equiv_aux {W : Type*} [AddCommGroup W] [Module F W]
    {R₀ U₀ : Submodule F W} (hRU : R₀ ≤ U₀)
    {v : W} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    {S : R₀ →ₗ[F] W} (hS : R₀.IsSimpleMap S)
    {q : W ⧸ U₀} {r₀ : R₀} (hr₀ : U₀.mkQ (S r₀) = -q) :
    let K : Submodule F R₀ := LinearMap.ker (U₀.mkQ.comp S)
    let K_U : Submodule F U₀ := K.map (Submodule.inclusion hRU)
    let w₀ : U₀ := ⟨v + (r₀ : W), add_mem hvU (hRU r₀.2)⟩
    ∃ (hw₀_notMem : w₀ ∉ K_U) (S_K : K_U →ₗ[F] U₀),
      K_U.IsSimpleMap S_K ∧
      Nonempty ({x : W // U₀.mkQ x = q ∧ ¬ U₀.IsSimpleMap (extendAlong hRU hvU hvR hspan S x)} ≃
        {z : U₀ // ¬ (K_U ⊔ (F ∙ w₀)).IsSimpleMap
          (extendAlong le_sup_left
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₀))
            hw₀_notMem rfl S_K z)}) := by
  intro K K_U w₀
  have hw₀_notMem : w₀ ∉ K_U := by
    rintro ⟨k, -, hkw⟩
    have hval : (k : W) = v + (r₀ : W) := congr_arg Subtype.val hkw
    exact hvR (by rw [eq_sub_of_add_eq hval.symm]; exact sub_mem k.2 r₀.2)
  let K' : Submodule F U₀ := K_U ⊔ (F ∙ w₀)
  have hw₀_mem : w₀ ∈ K' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₀)
  let eK : K ≃ₗ[F] K_U :=
    Submodule.equivMapOfInjective (Submodule.inclusion hRU) (Submodule.inclusion_injective hRU) K
  let S_K_from_K : K →ₗ[F] U₀ :=
    { toFun := fun k ↦ ⟨S k.1, (Submodule.Quotient.mk_eq_zero U₀).mp k.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add S a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smul S c a.1) }
  let S_K : K_U →ₗ[F] U₀ := S_K_from_K.comp eK.symm.toLinearMap
  have hSK_apply : ∀ k : K,
      S_K (eK k) = ⟨S k.1, (Submodule.Quotient.mk_eq_zero U₀).mp k.2⟩ := fun k ↦ by
    simp [S_K, S_K_from_K]
  have hSK_simple : K_U.IsSimpleMap S_K := by
    rw [isSimpleMap_iff_submodule]
    intro M hM hMK hMinv
    have hM'le : M.map U₀.subtype ≤ R₀ := by
      rintro _ ⟨u, hu, rfl⟩; rcases hMK hu with ⟨k, -, rfl⟩; exact k.2
    refine isSimpleMap_iff_submodule.mp hS (M.map U₀.subtype)
      (map_ne_bot_of_injective U₀.injective_subtype hM) hM'le fun x hx ↦ ?_
    rcases hx with ⟨u, hu, rfl⟩
    rcases hMK hu with ⟨k, hk, hku⟩
    have hu_eK : (⟨u, hMK hu⟩ : K_U) = eK ⟨k, hk⟩ := Subtype.ext hku.symm
    have hSk_eq : (S_K ⟨u, hMK hu⟩ : W) = S k := by rw [hu_eK, hSK_apply]
    have harg : (⟨U₀.subtype u, hM'le ⟨u, hu, rfl⟩⟩ : R₀) = k :=
      Subtype.ext (congr_arg Subtype.val hku).symm
    rw [harg, ← hSk_eq]
    exact ⟨S_K ⟨u, hMK hu⟩, hMinv u hu, rfl⟩
  let Sx : W → (U₀ →ₗ[F] W) := extendAlong hRU hvU hvR hspan S
  have hS_x_iff : ∀ (x : W) (hxq : U₀.mkQ x = q),
      U₀.IsSimpleMap (Sx x) ↔
        K'.IsSimpleMap (extendAlong le_sup_left hw₀_mem hw₀_notMem rfl S_K
          ⟨S r₀ + x, (Submodule.Quotient.mk_eq_zero U₀).mp (by
            rw [← Submodule.mkQ_apply, map_add, hr₀, hxq, neg_add_cancel])⟩) := by
    intro x hxq
    have hker_eq : U₀.simpleKer (Sx x) = K' := by
      ext u
      obtain ⟨⟨r₁, c⟩, rfl⟩ := (addSpanSingletonEquiv hRU hvU hvR hspan).surjective u
      rw [mem_simpleKer_iff, extendAlong_add_smul, ← Submodule.Quotient.mk_eq_zero U₀,
        ← Submodule.mkQ_apply, map_add, map_smul, hxq]
      have hτeq : U₀.mkQ (S r₁) + c • q = (U₀.mkQ.comp S) (r₁ - c • r₀) := by
        simp only [map_sub, map_smul, LinearMap.comp_apply, hr₀, smul_neg, sub_neg_eq_add]
      rw [hτeq]
      constructor
      · intro h0
        have hdecomp : addSpanSingletonEquiv hRU hvU hvR hspan (r₁, c) =
            Submodule.inclusion hRU (r₁ - c • r₀) + c • w₀ := by
          apply Subtype.ext
          simp only [addSpanSingletonEquiv_apply, Submodule.coe_add, Submodule.coe_inclusion,
            Submodule.coe_sub, Submodule.coe_smul_of_tower, w₀, smul_add]
          abel
        rw [hdecomp]
        exact Submodule.add_mem_sup ⟨r₁ - c • r₀, h0, rfl⟩
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w₀))
      · intro hmemK'
        rcases Submodule.mem_sup.mp hmemK' with ⟨a, ha, b, hb, hab⟩
        rcases ha with ⟨k, hk, rfl⟩
        rcases Submodule.mem_span_singleton.mp hb with ⟨c', rfl⟩
        have hpair : (r₁, c) = (k + c' • r₀, c') :=
          (addSpanSingletonEquiv hRU hvU hvR hspan).injective (by
            rw [← hab]; apply Subtype.ext
            simp only [addSpanSingletonEquiv_apply, Submodule.coe_add, Submodule.coe_inclusion,
              Submodule.coe_smul_of_tower, w₀, smul_add]
            abel)
        have hr₁ : r₁ = k + c' • r₀ := congr_arg Prod.fst hpair
        have hc : c = c' := congr_arg Prod.snd hpair
        rw [hr₁, hc, add_sub_cancel_right]
        exact hk
    rw [isSimpleMap_iff_simpleKerMap]
    set z : U₀ := ⟨S r₀ + x, (Submodule.Quotient.mk_eq_zero U₀).mp (by
      rw [← Submodule.mkQ_apply, map_add, hr₀, hxq, neg_add_cancel])⟩
    have hmap_eq :
        (U₀.simpleKerMap (Sx x)).comp
            (LinearEquiv.ofEq K' (U₀.simpleKer (Sx x)) hker_eq.symm).toLinearMap =
          extendAlong le_sup_left hw₀_mem hw₀_notMem rfl S_K z := by
      ext u
      obtain ⟨⟨a, c⟩, rfl⟩ :=
        (addSpanSingletonEquiv (le_sup_left : K_U ≤ K') hw₀_mem hw₀_notMem rfl).surjective u
      rw [extendAlong_add_smul]
      rcases a.2 with ⟨k, hk, hka⟩
      have ha_eq : a = eK ⟨k, hk⟩ := Subtype.ext hka.symm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_simpleKerMap_apply,
        Submodule.coe_add, Submodule.coe_smul_of_tower, ha_eq, hSK_apply, z]
      have harg : (addSpanSingletonEquiv (le_sup_left : K_U ≤ K') hw₀_mem hw₀_notMem rfl
          (eK ⟨k, hk⟩, c) : U₀) = addSpanSingletonEquiv hRU hvU hvR hspan (k + c • r₀, c) := by
        apply Subtype.ext
        simp only [addSpanSingletonEquiv_apply, Submodule.coe_add, Submodule.coe_smul_of_tower, w₀]
        change (k : W) + c • (v + (r₀ : W)) = (k : W) + c • (r₀ : W) + c • v
        rw [smul_add]; abel
      change Sx x (addSpanSingletonEquiv (le_sup_left : K_U ≤ K') hw₀_mem hw₀_notMem rfl
        (eK ⟨k, hk⟩, c) : U₀) = S k + c • (S r₀ + x)
      rw [harg, extendAlong_add_smul, map_add, map_smul, smul_add]; abel
    refine ⟨fun h ↦ hmap_eq ▸ h.of_eq hker_eq.symm, fun h ↦ ?_⟩
    rw [← hmap_eq] at h
    have hcomp :
        ((U₀.simpleKerMap (Sx x)).comp
            (LinearEquiv.ofEq K' (U₀.simpleKer (Sx x)) hker_eq.symm).toLinearMap).comp
          (LinearEquiv.ofEq (U₀.simpleKer (Sx x)) K' hker_eq).toLinearMap =
        U₀.simpleKerMap (Sx x) := by ext y; rfl
    exact hcomp ▸ h.of_eq hker_eq
  refine ⟨hw₀_notMem, S_K, hSK_simple, ⟨{
    toFun := fun ⟨x, hxq, hnx⟩ ↦
      ⟨⟨S r₀ + x, (Submodule.Quotient.mk_eq_zero U₀).mp (by
        rw [← Submodule.mkQ_apply, map_add, hr₀, hxq, neg_add_cancel])⟩,
        fun h ↦ hnx ((hS_x_iff x hxq).mpr h)⟩
    invFun := fun ⟨z, hnz⟩ ↦
      have hzq : U₀.mkQ ((z : W) - S r₀) = q := by
        rw [map_sub, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U₀).mpr z.2, zero_sub,
          hr₀, neg_neg]
      ⟨(z : W) - S r₀, hzq, fun h ↦ hnz (by
        have h' := (hS_x_iff ((z : W) - S r₀) hzq).mp h
        have hz_eq : (⟨S r₀ + ((z : W) - S r₀),
            (Submodule.Quotient.mk_eq_zero U₀).mp (by
              rw [← Submodule.mkQ_apply, map_add, hr₀, hzq, neg_add_cancel])⟩ : U₀) = z :=
          Subtype.ext (add_sub_cancel (S r₀) (z : W))
        exact hz_eq ▸ h')⟩
    left_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (add_sub_cancel_left (S r₀) x)
    right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel (S r₀) (z : W))) }⟩⟩

private theorem card_not_isSimpleMap_extendAlong_aux :
    ∀ (r : ℕ) {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      {R₀ U₀ : Submodule F W} (hRU : R₀ ≤ U₀),
      Module.finrank F R₀ = r → Module.finrank F U₀ = r + 1 →
      r + 2 ≤ Module.finrank F W →
      ∀ {v : W} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
        {S : R₀ →ₗ[F] W}, R₀.IsSimpleMap S →
        Nat.card {x : W // ¬ U₀.IsSimpleMap (extendAlong hRU hvU hvR hspan S x)} =
          Nat.card F ^ (r + 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro W _ _ _ R₀ U₀ hRU hdimR hdimU hlt v hvU hvR hspan S hS
    have : Finite W := Module.finite_of_finite F
    let Sx : W → (U₀ →ₗ[F] W) := extendAlong hRU hvU hvR hspan S
    by_cases hr0 : r = 0
    · subst hr0
      have hUline : U₀ = F ∙ v := by rw [← hspan, eq_bot_of_finrank_eq_zero hdimR, bot_sup_eq]
      have hv0 : v ≠ 0 := fun h0 ↦ hvR (h0 ▸ zero_mem R₀)
      have hiff : ∀ x : W, ¬ U₀.IsSimpleMap (Sx x) ↔ x ∈ U₀ := fun x ↦ by
        have h1 : (F ∙ v).IsSimpleMap
            ((Sx x).comp (LinearEquiv.ofEq (F ∙ v) U₀ hUline.symm).toLinearMap) ↔ x ∉ F ∙ v := by
          rw [isSimpleMap_span_singleton_iff hv0]
          have hval : ((Sx x).comp (LinearEquiv.ofEq (F ∙ v) U₀ hUline.symm).toLinearMap)
              ⟨v, Submodule.mem_span_singleton_self v⟩ = x :=
            extendAlong_self hRU hvU hvR hspan S x
          rw [hval]
        have hmem : x ∈ F ∙ v ↔ x ∈ U₀ := by rw [hUline]
        have htr : U₀.IsSimpleMap (Sx x) ↔ x ∉ U₀ := by
          refine ⟨fun h ↦ mt hmem.mpr (h1.mp (h.of_eq hUline.symm)), fun h ↦ ?_⟩
          have h' := (h1.mpr (mt hmem.mp h)).of_eq hUline
          have hcomp :
              ((Sx x).comp (LinearEquiv.ofEq (F ∙ v) U₀ hUline.symm).toLinearMap).comp
                (LinearEquiv.ofEq U₀ (F ∙ v) hUline).toLinearMap = Sx x := by ext y; rfl
          exact hcomp ▸ h'
        rw [htr, not_not]
      rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
        Module.natCard_eq_pow_finrank (K := F), hdimU]
    · let τ : R₀ →ₗ[F] W ⧸ U₀ := U₀.mkQ.comp S
      let K : Submodule F R₀ := LinearMap.ker τ
      set s : ℕ := Module.finrank F (LinearMap.range τ)
      have hrn : s + Module.finrank F K = r := by
        simpa [s, K, hdimR] using LinearMap.finrank_range_add_finrank_ker τ
      by_cases hs0 : s = 0
      · have hτ0 : ∀ y : R₀, S y ∈ U₀ := fun y ↦ by
          have : Subsingleton (LinearMap.range τ) := Module.finrank_zero_iff.mp hs0
          exact (Submodule.Quotient.mk_eq_zero U₀).mp
            (congr_arg Subtype.val (Subsingleton.elim (⟨τ y, ⟨y, rfl⟩⟩ : LinearMap.range τ) 0))
        have hU₀ne : U₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimU; omega
        have hiff : ∀ x : W, ¬ U₀.IsSimpleMap (Sx x) ↔ x ∈ U₀ := fun x ↦ ⟨fun hnot ↦ by
          by_contra hxU
          refine hnot (isSimpleMap_of_simpleKer_le_range_inclusion hRU hS
            (extendAlong_comp_inclusion hRU hvU hvR hspan S x) fun u hu ↦ ?_)
          obtain ⟨⟨y, c⟩, rfl⟩ := (addSpanSingletonEquiv hRU hvU hvR hspan).surjective u
          have hcx : c • x ∈ U₀ := by
            have := sub_mem (by simpa [Sx] using mem_simpleKer_iff.mp hu) (hτ0 y)
            simpa using this
          have hc0 : c = 0 := by
            by_contra hc
            have h := Submodule.smul_mem U₀ c⁻¹ hcx
            rw [inv_smul_smul₀ hc] at h
            exact hxU h
          exact ⟨y, Subtype.ext (by simp [hc0])⟩,
          fun hxU ↦ not_isSimpleMap_of_range_le hU₀ne (by
            rintro _ ⟨u, rfl⟩
            obtain ⟨⟨y, c⟩, rfl⟩ := (addSpanSingletonEquiv hRU hvU hvR hspan).surjective u
            simpa [Sx] using add_mem (hτ0 y) (Submodule.smul_mem U₀ c hxU))⟩
        rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
          Module.natCard_eq_pow_finrank (K := F), hdimU]
      · have hK_lt : Module.finrank F K < r := by omega
        have hmkQ_mem : ∀ x : W, ¬ U₀.IsSimpleMap (Sx x) → U₀.mkQ x ∈ LinearMap.range τ := by
          intro x hnot
          by_contra hxrange
          refine hnot (isSimpleMap_of_simpleKer_le_range_inclusion hRU hS
            (extendAlong_comp_inclusion hRU hvU hvR hspan S x) fun u hu ↦ ?_)
          obtain ⟨⟨y, c⟩, rfl⟩ := (addSpanSingletonEquiv hRU hvU hvR hspan).surjective u
          have hq0 : τ y + c • U₀.mkQ x = 0 := by
            have hmem : S y + c • x ∈ U₀ := by simpa [Sx] using mem_simpleKer_iff.mp hu
            simpa [τ] using (Submodule.Quotient.mk_eq_zero U₀).mpr hmem
          have hc0 : c = 0 := by
            by_contra hc
            have hcx : c • U₀.mkQ x = τ (-y) := by
              rw [map_neg]; exact eq_neg_of_add_eq_zero_right hq0
            exact hxrange ⟨c⁻¹ • (-y), by rw [map_smul, ← hcx, inv_smul_smul₀ hc]⟩
          exact ⟨y, Subtype.ext (by simp [hc0])⟩
        let fiber : LinearMap.range τ → Type _ := fun q ↦
          {x : W // U₀.mkQ x = q.1 ∧ ¬ U₀.IsSimpleMap (Sx x)}
        have hpart : {x : W // ¬ U₀.IsSimpleMap (Sx x)} ≃ Σ q : LinearMap.range τ, fiber q :=
          { toFun := fun x ↦ ⟨⟨U₀.mkQ x.1, hmkQ_mem x.1 x.2⟩, ⟨x.1, rfl, x.2⟩⟩
            invFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, hx, _⟩⟩ ↦ by
              dsimp only at hx ⊢
              subst hx
              rfl }
        have hfiber_card : ∀ q : LinearMap.range τ,
            Nat.card (fiber q) = Nat.card F ^ (Module.finrank F K + 1) := fun q ↦ by
          obtain ⟨r₀, hr₀⟩ := neg_mem q.2
          obtain ⟨hw₀_notMem, S_K, hSK_simple, ⟨heq⟩⟩ :=
            coset_fiber_equiv_aux hRU hvU hvR hspan hS hr₀
          rw [Nat.card_congr heq]
          have hKU_dim : Module.finrank F (K.map (Submodule.inclusion hRU)) =
              Module.finrank F K :=
            (Submodule.equivMapOfInjective (Submodule.inclusion hRU)
              (Submodule.inclusion_injective hRU) K).symm.finrank_eq
          have hK'_dim := finrank_sup_span_singleton_of_notMem hw₀_notMem
          exact ih (Module.finrank F K) hK_lt (W := U₀) le_sup_left hKU_dim
            (by rw [hK'_dim, hKU_dim]) (by rw [hdimU]; omega)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) hw₀_notMem rfl
            hSK_simple
        have : Finite (W ⧸ U₀) := Module.finite_of_finite F
        have : Finite (LinearMap.range τ) := Subtype.finite
        rw [Nat.card_congr hpart, card_sigma_const hfiber_card,
          Module.natCard_eq_pow_finrank (K := F), ← pow_add]
        congr 1; omega

/-- Arora–Ram–Venkateswarlu nonsimple extension count: over a finite field $F$, given subspaces
$R_0 \le U_0 \le W$ with $\dim_F U_0 = \dim_F R_0 + 1$, $\dim_F R_0 + 2 \le \dim_F W$, a vector
$v \in U_0 \setminus R_0$ with $R_0 \sqcup F \cdot v = U_0$, and a simple map $S : R_0 \to_F W$,
exactly $|F|^{\dim_F R_0 + 1}$ vectors $x \in W$ yield a nonsimple extension of $S$ sending
$v \mapsto x$. -/
theorem IsSimpleMap.card_not_isSimpleMap_extendAlong {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {R₀ U₀ : Submodule F W} (hRU : R₀ ≤ U₀)
    (hdimU : Module.finrank F U₀ = Module.finrank F R₀ + 1)
    (hlt : Module.finrank F R₀ + 2 ≤ Module.finrank F W)
    {v : W} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    {S : R₀ →ₗ[F] W} (hS : R₀.IsSimpleMap S) :
    Nat.card {x : W // ¬ U₀.IsSimpleMap (extendAlong hRU hvU hvR hspan S x)} =
      Nat.card F ^ (Module.finrank F R₀ + 1) :=
  card_not_isSimpleMap_extendAlong_aux (Module.finrank F R₀) hRU rfl hdimU hlt hvU hvR hspan hS

/-- Arora–Ram–Venkateswarlu simple extension count (vector form): under the same hypotheses,
exactly $|F|^{\dim_F W} - |F|^{\dim_F R_0 + 1}$ vectors $x \in W$ yield a simple extension of $S$
sending $v \mapsto x$. -/
theorem IsSimpleMap.card_isSimpleMap_extendAlong {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {R₀ U₀ : Submodule F W} (hRU : R₀ ≤ U₀)
    (hdimU : Module.finrank F U₀ = Module.finrank F R₀ + 1)
    (hlt : Module.finrank F R₀ + 2 ≤ Module.finrank F W)
    {v : W} (hvU : v ∈ U₀) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = U₀)
    {S : R₀ →ₗ[F] W} (hS : R₀.IsSimpleMap S) :
    Nat.card {x : W // U₀.IsSimpleMap (extendAlong hRU hvU hvR hspan S x)} =
      Nat.card F ^ Module.finrank F W - Nat.card F ^ (Module.finrank F R₀ + 1) := by
  have : Finite W := Module.finite_of_finite F
  have hsum := card_subtype_add_card_not
    (fun x : W ↦ U₀.IsSimpleMap (extendAlong hRU hvU hvR hspan S x))
  rw [hS.card_not_isSimpleMap_extendAlong hRU hdimU hlt hvU hvR hspan,
    Module.natCard_eq_pow_finrank (K := F) (V := W)] at hsum
  omega

/-- Arora–Ram–Venkateswarlu simple extension count (coordinate-free form): over a finite field $F$,
given subspaces $R_0 \le U_0 \le W$ with $\dim_F U_0 = \dim_F R_0 + 1$ and
$\dim_F R_0 + 2 \le \dim_F W$, every simple map $S : R_0 \to_F W$ has exactly
$|F|^{\dim_F W} - |F|^{\dim_F R_0 + 1}$ simple extensions $S' : U_0 \to_F W$. -/
theorem IsSimpleMap.card_isSimpleMap_extensions {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {R₀ U₀ : Submodule F W} (hRU : R₀ ≤ U₀)
    (hdimU : Module.finrank F U₀ = Module.finrank F R₀ + 1)
    (hlt : Module.finrank F R₀ + 2 ≤ Module.finrank F W)
    {S : R₀ →ₗ[F] W} (hS : R₀.IsSimpleMap S) :
    Nat.card {S' : U₀ →ₗ[F] W // U₀.IsSimpleMap S' ∧ S'.comp (Submodule.inclusion hRU) = S} =
      Nat.card F ^ Module.finrank F W - Nat.card F ^ (Module.finrank F R₀ + 1) := by
  have hnot_le : ¬ U₀ ≤ R₀ := fun h ↦ by
    have hEq := le_antisymm hRU h; rw [hEq] at hdimU; omega
  obtain ⟨v, hvU, hvR⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hspan : R₀ ⊔ (F ∙ v) = U₀ := sup_span_singleton_eq_of_finrank_eq_succ hRU hdimU hvU hvR
  let e : {x : W // U₀.IsSimpleMap (extendAlong hRU hvU hvR hspan S x)} ≃
      {S' : U₀ →ₗ[F] W // U₀.IsSimpleMap S' ∧ S'.comp (Submodule.inclusion hRU) = S} :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨extendAlong hRU hvU hvR hspan S x, hx, extendAlong_comp_inclusion hRU hvU hvR hspan S x⟩
      invFun := fun ⟨S', hS's, hS'c⟩ ↦
        ⟨S' ⟨v, hvU⟩, by
          have hEq : extendAlong hRU hvU hvR hspan S (S' ⟨v, hvU⟩) = S' :=
            congr_arg Subtype.val ((extendAlongEquiv hRU hvU hvR hspan S).right_inv ⟨S', hS'c⟩)
          rwa [hEq]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (extendAlong_self hRU hvU hvR hspan S x)
      right_inv := fun ⟨S', _, hS'c⟩ ↦ by
        have hEq : extendAlong hRU hvU hvR hspan S (S' ⟨v, hvU⟩) = S' :=
          congr_arg Subtype.val ((extendAlongEquiv hRU hvU hvR hspan S).right_inv ⟨S', hS'c⟩)
        exact Subtype.ext hEq }
  rw [← Nat.card_congr e]
  exact hS.card_isSimpleMap_extendAlong hRU hdimU hlt hvU hvR hspan

/-- Binary hyperplane affine-avoidance lemma: over a field $F$ with $|F| = 2$, let
$R_0 \le H \le W$ satisfy $\dim_F R_0 + 2 = \dim_F W$ and $\dim_F H + 1 = \dim_F W$, let
$v \in H \setminus R_0$ with $R_0 \sqcup F \cdot v = H$, and let $S : R_0 \to_F W$ be a simple map
not mapping $R_0$ into $H$. Then for every $a \in W$, there exists $x \in W$ such that
`extendAlong ... S x` is simple on $H$ and $x - a \notin H$. -/
theorem IsSimpleMap.exists_isSimpleMap_extendAlong_sub_notMem
    (hF2 : Nat.card F = 2) {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {R₀ H : Submodule F W} (hRH : R₀ ≤ H)
    (hdimR : Module.finrank F R₀ + 2 = Module.finrank F W)
    (hdimH : Module.finrank F H + 1 = Module.finrank F W)
    {v : W} (hvH : v ∈ H) (hvR : v ∉ R₀) (hspan : R₀ ⊔ (F ∙ v) = H)
    {S : R₀ →ₗ[F] W} (hS : R₀.IsSimpleMap S) (hSnotH : ¬ ∀ r : R₀, S r ∈ H) (a : W) :
    ∃ x : W, H.IsSimpleMap (extendAlong hRH hvH hvR hspan S x) ∧ x - a ∉ H := by
  classical
  have : Finite W := Module.finite_of_finite F
  have : Fintype F := Fintype.ofFinite F
  have : Fintype W := Fintype.ofFinite W
  have : Fintype (W ⧸ H) := Fintype.ofFinite (W ⧸ H)
  have htwo : (1 : F) + 1 = 0 := by
    have hcardF : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
    have hall : ∀ c : F, c = 0 ∨ c = 1 := fun c ↦ by
      have hsub : ({0, 1} : Finset F) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcardF])
      have hc : c ∈ ({0, 1} : Finset F) := hsub ▸ Finset.mem_univ c
      simpa using hc
    rcases hall (1 + 1) with h0 | h1
    · exact h0
    · exfalso
      simp at h1
  have hadd_self : ∀ w : W, w + w = 0 := fun w ↦ by
    calc w + w = (1 : F) • w + (1 : F) • w := by simp
      _ = ((1 : F) + 1) • w := (add_smul 1 1 w).symm
      _ = 0 := by rw [htwo, zero_smul]
  by_contra hcontra
  push Not at hcontra
  let Sx : W → (H →ₗ[F] W) := extendAlong hRH hvH hvR hspan S
  let E : Finset W := Finset.univ.filter fun x ↦ H.IsSimpleMap (Sx x)
  let A : Finset W := Finset.univ.filter fun x ↦ x - a ∈ H
  have hEA : E ⊆ A := fun x hx ↦ by
    simp only [E, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hcontra x hx
  have hEcard : E.card = 2 ^ Module.finrank F H := by
    have hRH_dim : Module.finrank F R₀ + 1 = Module.finrank F H := by omega
    have hcardE := hS.card_isSimpleMap_extendAlong hRH hRH_dim.symm (by omega) hvH hvR hspan
    rw [hF2, Nat.card_eq_fintype_card, Fintype.card_subtype, hRH_dim, ← hdimH, pow_succ] at hcardE
    have hEq : E.card = (Finset.univ.filter fun x : W ↦
        H.IsSimpleMap (extendAlong hRH hvH hvR hspan S x)).card := rfl
    rw [hEq, hcardE]
    omega
  have hAcard : A.card = 2 ^ Module.finrank F H := by
    have heq : {x : W // x - a ∈ H} ≃ H :=
      { toFun := fun x ↦ ⟨x.1 - a, x.2⟩
        invFun := fun y ↦ ⟨(y : W) + a, by simp⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 a)
        right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right (y : W) a) }
    have h1 := Nat.card_congr heq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Module.natCard_eq_pow_finrank (K := F),
      hF2] at h1
    exact h1
  have hEeqA : E = A := Finset.eq_of_subset_of_card_le hEA (by rw [hEcard, hAcard])
  have hv0 : v ≠ 0 := fun h0 ↦ hvR (h0 ▸ zero_mem R₀)
  have hanotH : a ∉ H := fun haH ↦ by
    have h0inE : (0 : W) ∈ E := by
      rw [hEeqA]; simp [A, neg_mem haH]
    exact not_isSimpleMap_of_apply_eq_zero (x := ⟨v, hvH⟩)
      (fun h0 ↦ hv0 (congr_arg Subtype.val h0)) (extendAlong_self hRH hvH hvR hspan S 0)
      (by simpa [E] using h0inE)
  have hquot_card : Fintype.card (W ⧸ H) = 2 := by
    have hqdim : Module.finrank F (W ⧸ H) = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank H; omega
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F), hF2, hqdim, pow_one]
  have hqa_ne : H.mkQ a ≠ 0 := fun h0 ↦ hanotH ((Submodule.Quotient.mk_eq_zero H).mp h0)
  have hquot_cases : ∀ y : W ⧸ H, y = 0 ∨ y = H.mkQ a := fun y ↦ by
    have hsub : ({0, H.mkQ a} : Finset (W ⧸ H)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hqa_ne.symm, hquot_card])
    have hy : y ∈ ({0, H.mkQ a} : Finset (W ⧸ H)) := hsub ▸ Finset.mem_univ y
    simpa using hy
  push Not at hSnotH
  obtain ⟨r, hrnotH⟩ := hSnotH
  have hSr_simple : H.IsSimpleMap (Sx (S r)) := by
    have hSr_in_A : S r ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hquot_cases (H.mkQ (S r)) with h0 | ha
      · exact (hrnotH ((Submodule.Quotient.mk_eq_zero H).mp h0)).elim
      · exact (Submodule.Quotient.mk_eq_zero H).mp (by
          rw [← Submodule.mkQ_apply, map_sub, ha, sub_self])
    simpa [E] using (hEeqA.symm ▸ hSr_in_A : S r ∈ E)
  let u : H := addSpanSingletonEquiv hRH hvH hvR hspan (r, 1)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hval : (r : W) + v = 0 := by
      have h := congr_arg Subtype.val hu0
      simpa [u] using h
    exact hvR (by rw [eq_neg_of_add_eq_zero_right hval]; exact neg_mem r.2)
  have hSxu0 : Sx (S r) u = 0 := by
    change extendAlong hRH hvH hvR hspan S (S r)
      (addSpanSingletonEquiv hRH hvH hvR hspan (r, 1)) = 0
    rw [extendAlong_add_smul, one_smul, hadd_self]
  exact not_isSimpleMap_of_apply_eq_zero hu_ne hSxu0 hSr_simple

/-- Coordinate-free binary hyperplane affine-avoidance lemma: under the hypotheses of
`exists_isSimpleMap_extendAlong_sub_notMem`, there exists a simple extension $S' : H \to_F W$ of
$S$ satisfying $S'(v) - a \notin H$. -/
theorem IsSimpleMap.exists_isSimpleMap_extension_sub_notMem
    (hF2 : Nat.card F = 2) {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {R₀ H : Submodule F W} (hRH : R₀ ≤ H)
    (hdimR : Module.finrank F R₀ + 2 = Module.finrank F W)
    (hdimH : Module.finrank F H + 1 = Module.finrank F W)
    {v : W} (hvH : v ∈ H) (hvR : v ∉ R₀)
    {S : R₀ →ₗ[F] W} (hS : R₀.IsSimpleMap S) (hSnotH : ¬ ∀ r : R₀, S r ∈ H) (a : W) :
    ∃ S' : H →ₗ[F] W, H.IsSimpleMap S' ∧ S'.comp (Submodule.inclusion hRH) = S ∧
      S' ⟨v, hvH⟩ - a ∉ H := by
  have hspan : R₀ ⊔ (F ∙ v) = H :=
    sup_span_singleton_eq_of_finrank_eq_succ hRH (by omega) hvH hvR
  obtain ⟨x, hxS, hxa⟩ :=
    hS.exists_isSimpleMap_extendAlong_sub_notMem hF2 hRH hdimR hdimH hvH hvR hspan hSnotH a
  exact ⟨extendAlong hRH hvH hvR hspan S x, hxS,
    extendAlong_comp_inclusion hRH hvH hvR hspan S x, by simpa using hxa⟩

/-! ### Ram's irreducible extension theorem and simple map enumeration -/

private theorem card_end_charpoly_eq_and_comp_subtype_eq_aux :
    ∀ (s : ℕ) {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      {K : Submodule F U}, Module.finrank F K + (s + 1) = Module.finrank F U →
      ∀ {T : K →ₗ[F] U}, K.IsSimpleMap T →
      ∀ {g : F[X]}, g.Monic → Irreducible g → g.natDegree = Module.finrank F U →
      Nat.card {B : Module.End F U // B.charpoly = g ∧ B.comp K.subtype = T} =
        ∏ j ∈ Finset.Ico (Module.finrank F K + 1) (Module.finrank F U),
          (Nat.card F ^ Module.finrank F U - Nat.card F ^ j)
  | 0, U, _, _, _, K, hs, T, hT, g, hg, _, hdeg => by
    obtain ⟨B₀, ⟨hB₀T, hB₀g⟩, huniq⟩ := hT.existsUnique_end_charpoly_eq hs hg hdeg
    have : Unique {B : Module.End F U // B.charpoly = g ∧ B.comp K.subtype = T} :=
      { default := ⟨B₀, hB₀g, hB₀T⟩
        uniq := fun ⟨B, hBg, hBT⟩ ↦ Subtype.ext (huniq B ⟨hBT, hBg⟩) }
    rw [Nat.card_unique, hs, Finset.Ico_self, Finset.prod_empty]
  | s + 1, U, _, _, _, K, hs, T, hT, g, hg, hgirr, hdeg => by
    have : Finite U := Module.finite_of_finite F
    have hK_ne_top : K ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hs; omega
    obtain ⟨v, hvK⟩ : ∃ v : U, v ∉ K := by
      by_contra hall; push Not at hall
      exact hK_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    let U₀ : Submodule F U := K ⊔ (F ∙ v)
    have hKU : K ≤ U₀ := le_sup_left
    have hdimU₀ : Module.finrank F U₀ = Module.finrank F K + 1 :=
      finrank_sup_span_singleton_of_notMem hvK
    have hU₀_ne_top : U₀ ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hdimU₀; omega
    let Ext := {T' : U₀ →ₗ[F] U // U₀.IsSimpleMap T' ∧ T'.comp (Submodule.inclusion hKU) = T}
    let fiber : Ext → Type _ := fun T' ↦
      {B : Module.End F U // B.charpoly = g ∧ B.comp U₀.subtype = T'.1}
    have hpart : {B : Module.End F U // B.charpoly = g ∧ B.comp K.subtype = T} ≃
        Σ T' : Ext, fiber T' :=
      { toFun := fun ⟨B, hBg, hBT⟩ ↦
          ⟨⟨B.comp U₀.subtype,
            isSimpleMap_comp_subtype_of_irreducible_charpoly (hBg.symm ▸ hgirr) hU₀_ne_top,
            by ext x; exact LinearMap.congr_fun hBT x⟩,
          ⟨B, hBg, rfl⟩⟩
        invFun := fun ⟨⟨T', _, hT'K⟩, ⟨B, hBg, hBU₀⟩⟩ ↦
          ⟨B, hBg, by
            ext x
            exact (LinearMap.congr_fun hBU₀ (Submodule.inclusion hKU x)).trans
              (LinearMap.congr_fun hT'K x)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨T', hT's, hT'K⟩, ⟨B, hBg, hBU₀⟩⟩ ↦ by
          dsimp only at hBU₀ ⊢
          subst hBU₀
          rfl }
    have hfiber_card : ∀ T' : Ext,
        Nat.card (fiber T') =
          ∏ j ∈ Finset.Ico (Module.finrank F K + 2) (Module.finrank F U),
            (Nat.card F ^ Module.finrank F U - Nat.card F ^ j) := fun T' ↦ by
      have hih := card_end_charpoly_eq_and_comp_subtype_eq_aux s (K := U₀)
        (by omega) T'.2.1 hg hgirr hdeg
      simpa [fiber, hdimU₀, add_assoc] using hih
    have : Finite (U₀ →ₗ[F] U) := finite_linearMap_of_finite
    have : Finite (Module.End F U) := finite_linearMap_of_finite
    have : Finite Ext := Subtype.finite
    have : ∀ T' : Ext, Finite (fiber T') := fun _ ↦ Subtype.finite
    rw [Nat.card_congr hpart, card_sigma_const hfiber_card,
      hT.card_isSimpleMap_extensions hKU hdimU₀ (by omega)]
    have hins : insert (Module.finrank F K + 1)
        (Finset.Ico (Module.finrank F K + 2) (Module.finrank F U)) =
        Finset.Ico (Module.finrank F K + 1) (Module.finrank F U) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [← hins, Finset.prod_insert (by simp)]

/-- Ram's general irreducible extension theorem: over a finite field $F$, given a proper subspace
$K \neq \top$ of a finite-dimensional vector space $U$, a simple map $T : K \to_F U$, and a monic
irreducible polynomial $g \in F[X]$ of degree $\dim_F U$, the number of endomorphisms
$B \in \mathrm{End}_F(U)$ extending $T$ with $\chi_B = g$ is
$\prod_{j = \dim_F K + 1}^{\dim_F U - 1} (|F|^{\dim_F U} - |F|^j)$. -/
theorem IsSimpleMap.card_end_charpoly_eq_and_comp_subtype_eq {U : Type*} [AddCommGroup U]
    [Module F U] [FiniteDimensional F U] {K : Submodule F U} (hK : K ≠ ⊤)
    {T : K →ₗ[F] U} (hT : K.IsSimpleMap T)
    {g : F[X]} (hg : g.Monic) (hgirr : Irreducible g)
    (hdeg : g.natDegree = Module.finrank F U) :
    Nat.card {B : Module.End F U // B.charpoly = g ∧ B.comp K.subtype = T} =
      ∏ j ∈ Finset.Ico (Module.finrank F K + 1) (Module.finrank F U),
        (Nat.card F ^ Module.finrank F U - Nat.card F ^ j) := by
  have hlt : Module.finrank F K < Module.finrank F U := by
    simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hK)
  exact card_end_charpoly_eq_and_comp_subtype_eq_aux (Module.finrank F U - Module.finrank F K - 1)
    (by omega) hT hg hgirr hdeg

/-- Exact enumeration of all simple linear maps $T : K \to_F U$ from a subspace $K \le U$ of a
finite-dimensional vector space $U$ over a finite field $F$:
$\#\{T : K \to_F U \mid T \text{ is simple}\} = \prod_{j = 1}^{\dim_F K} (|F|^{\dim_F U} - |F|^j)$.
When $K = \top$ and $\dim_F U \ge 1$, both sides equal $0$. -/
theorem card_isSimpleMap {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (K : Submodule F U) :
    Nat.card {T : K →ₗ[F] U // K.IsSimpleMap T} =
      ∏ j ∈ Finset.Ico 1 (Module.finrank F K + 1),
        (Nat.card F ^ Module.finrank F U - Nat.card F ^ j) := by
  have : Finite U := Module.finite_of_finite F
  by_cases htop : K = ⊤
  · subst htop
    by_cases hdim0 : Module.finrank F U = 0
    · have : Subsingleton U := Module.finrank_zero_iff.mp hdim0
      have : Unique {T : (⊤ : Submodule F U) →ₗ[F] U // (⊤ : Submodule F U).IsSimpleMap T} :=
        { default := ⟨0, by rw [Subsingleton.elim (⊤ : Submodule F U) ⊥]; exact isSimpleMap_bot _⟩
          uniq := fun ⟨T, _⟩ ↦ Subtype.ext (Subsingleton.elim T 0) }
      rw [Nat.card_unique, finrank_top, hdim0, Finset.Ico_self, Finset.prod_empty]
    · have htop_ne_bot : (⊤ : Submodule F U) ≠ ⊥ := fun h ↦
        hdim0 (by rw [← finrank_top (R := F) (M := U), h, finrank_bot])
      have : IsEmpty {T : (⊤ : Submodule F U) →ₗ[F] U // (⊤ : Submodule F U).IsSimpleMap T} :=
        ⟨fun ⟨T, hT⟩ ↦ not_isSimpleMap_of_range_le htop_ne_bot le_top hT⟩
      rw [Nat.card_of_isEmpty, finrank_top]
      symm
      exact Finset.prod_eq_zero (i := Module.finrank F U)
        (by rw [Finset.mem_Ico]; omega) (Nat.sub_self _)
  · have hlt : Module.finrank F K < Module.finrank F U := by
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
    suffices ∀ (k : ℕ) (K' : Submodule F U), Module.finrank F K' = k → k < Module.finrank F U →
        Nat.card {T : K' →ₗ[F] U // K'.IsSimpleMap T} =
          ∏ j ∈ Finset.Ico 1 (k + 1), (Nat.card F ^ Module.finrank F U - Nat.card F ^ j) from
      this (Module.finrank F K) K rfl hlt
    intro k
    induction k with
    | zero =>
      intro K' hdim _
      have hKbot : K' = ⊥ := eq_bot_of_finrank_eq_zero hdim
      subst hKbot
      have : Unique {T : (⊥ : Submodule F U) →ₗ[F] U // (⊥ : Submodule F U).IsSimpleMap T} :=
        { default := ⟨0, isSimpleMap_bot 0⟩
          uniq := fun ⟨T, _⟩ ↦ Subtype.ext (by
            ext ⟨x, hx⟩
            have hx0 : (⟨x, hx⟩ : (⊥ : Submodule F U)) = 0 :=
              Subtype.ext ((Submodule.mem_bot F).mp hx)
            rw [hx0, map_zero, LinearMap.zero_apply]) }
      rw [Nat.card_unique, Finset.Ico_self, Finset.prod_empty]
    | succ k ih =>
      intro K' hdim hklt
      let bK' : Module.Basis (Fin (k + 1)) F K' :=
        (Module.finBasis F K').reindex (finCongr hdim)
      let R₀ : Submodule F U :=
        (Submodule.span F (Set.range fun j : Fin k ↦ bK' j.castSucc)).map K'.subtype
      have hRK' : R₀ ≤ K' := Submodule.map_subtype_le K' _
      have hR_dim : Module.finrank F R₀ = k := by
        have hli : LinearIndependent F (fun j : Fin k ↦ bK' j.castSucc) :=
          bK'.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective k)
        exact (Submodule.equivMapOfInjective K'.subtype
          K'.injective_subtype _).symm.finrank_eq.trans
          (by rw [finrank_span_eq_card hli, Fintype.card_fin])
      let Base := {S : R₀ →ₗ[F] U // R₀.IsSimpleMap S}
      let fiber : Base → Type _ := fun S ↦
        {T : K' →ₗ[F] U // K'.IsSimpleMap T ∧ T.comp (Submodule.inclusion hRK') = S.1}
      have hpart : {T : K' →ₗ[F] U // K'.IsSimpleMap T} ≃ Σ S : Base, fiber S :=
        { toFun := fun ⟨T, hT⟩ ↦
            ⟨⟨T.comp (Submodule.inclusion hRK'), hT.comp_inclusion hRK'⟩, ⟨T, hT, rfl⟩⟩
          invFun := fun ⟨_, ⟨T, hT, _⟩⟩ ↦ ⟨T, hT⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨S, hS⟩, ⟨T, hT, hTS⟩⟩ ↦ by
            dsimp only at hTS ⊢
            subst hTS
            rfl }
      have hfiber_card : ∀ S : Base,
          Nat.card (fiber S) = Nat.card F ^ Module.finrank F U - Nat.card F ^ (k + 1) := fun S ↦ by
        simpa [fiber, hR_dim] using S.2.card_isSimpleMap_extensions hRK' (by omega) (by omega)
      have : Finite (R₀ →ₗ[F] U) := finite_linearMap_of_finite
      have : Finite (K' →ₗ[F] U) := finite_linearMap_of_finite
      have : Finite Base := Subtype.finite
      have : ∀ S : Base, Finite (fiber S) := fun _ ↦ Subtype.finite
      rw [Nat.card_congr hpart, card_sigma_const hfiber_card, ih R₀ hR_dim (by omega),
        Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]

end FiniteField

end Submodule

namespace Module.End

section FiniteField

variable {F U : Type*} [Field F] [Finite F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- Cardinality of the conjugacy class of endomorphisms $B \in \mathrm{End}_F(U)$ having a given
monic irreducible characteristic polynomial $g \in F[X]$ of degree $\dim_F U$:
$\#\{B \in \mathrm{End}_F(U) \mid \chi_B = g\} = \prod_{j = 1}^{\dim_F U - 1}
(|F|^{\dim_F U} - |F|^j)$. -/
theorem card_charpoly_eq_of_irreducible {g : F[X]} (hg : g.Monic) (hgirr : Irreducible g)
    (hdeg : g.natDegree = Module.finrank F U) :
    Nat.card {B : End F U // B.charpoly = g} =
      ∏ j ∈ Finset.Ico 1 (Module.finrank F U),
        (Nat.card F ^ Module.finrank F U - Nat.card F ^ j) := by
  have hpos : 0 < Module.finrank F U := by
    rw [← hdeg]
    by_contra h0
    have hg1 : g = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hg (Nat.eq_zero_of_not_pos h0)
    exact hgirr.not_isUnit (hg1 ▸ isUnit_one)
  have hbot_ne_top : (⊥ : Submodule F U) ≠ ⊤ := fun h ↦ by
    have : Module.finrank F U = 0 := by
      rw [← finrank_top (R := F) (M := U), ← h, finrank_bot]
    omega
  have heq : {B : End F U // B.charpoly = g} ≃
      {B : End F U // B.charpoly = g ∧ B.comp (⊥ : Submodule F U).subtype = 0} :=
    { toFun := fun ⟨B, hBg⟩ ↦
        ⟨B, hBg, by ext ⟨x, hx⟩; simp [(Submodule.mem_bot F).mp hx]⟩
      invFun := fun ⟨B, hBg, _⟩ ↦ ⟨B, hBg⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq]
  have hram := (Submodule.isSimpleMap_bot
    (0 : (⊥ : Submodule F U) →ₗ[F] U)).card_end_charpoly_eq_and_comp_subtype_eq
      hbot_ne_top hg hgirr hdeg
  simpa [finrank_bot] using hram

end FiniteField

end Module.End

/-! ### Concrete positive, negative, and counting witnesses on `ZMod 2 × ZMod 2` -/

namespace Submodule

/-- The first coordinate line $\mathbb{F}_2 \cdot (1, 0)$ inside
$\mathbb{F}_2 \times \mathbb{F}_2$. -/
def zmodTwoProdLine : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
  (ZMod 2) ∙ ((1 : ZMod 2), (0 : ZMod 2))

/-- Definitional unfolding of `Submodule.zmodTwoProdLine`. -/
theorem zmodTwoProdLine_def :
    zmodTwoProdLine = (ZMod 2) ∙ ((1 : ZMod 2), (0 : ZMod 2)) := by rfl

/-- Membership in `zmodTwoProdLine` is equivalent to vanishing of the second coordinate. -/
@[simp, grind =]
theorem mem_zmodTwoProdLine_iff {p : ZMod 2 × ZMod 2} :
    p ∈ zmodTwoProdLine ↔ p.2 = 0 := by
  rw [zmodTwoProdLine_def, Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨c, rfl⟩; simp, fun hp ↦ ⟨p.1, Prod.ext (by simp) (by simp [hp])⟩⟩

/-- Positive witness on the nontrivial space $\mathbb{F}_2 \times \mathbb{F}_2$: restricting the
coordinate shift $(a, b) \mapsto (0, a)$ to the line $\mathbb{F}_2 \cdot (1, 0)$ is a simple map. -/
theorem isSimpleMap_zmodTwoProd_shift :
    zmodTwoProdLine.IsSimpleMap
      ((LinearMap.prod 0 (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))).comp
        zmodTwoProdLine.subtype) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Prod.fst h)
  rw [zmodTwoProdLine_def, isSimpleMap_span_singleton_iff hv]
  change ((0 : ZMod 2), (1 : ZMod 2)) ∉ zmodTwoProdLine
  rw [mem_zmodTwoProdLine_iff]
  exact one_ne_zero

/-- Negative witness on the nontrivial space $\mathbb{F}_2 \times \mathbb{F}_2$: the canonical
inclusion of the line $\mathbb{F}_2 \cdot (1, 0)$ into $\mathbb{F}_2 \times \mathbb{F}_2$ is not
simple. -/
theorem not_isSimpleMap_zmodTwoProd_subtype :
    ¬ zmodTwoProdLine.IsSimpleMap zmodTwoProdLine.subtype := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Prod.fst h)
  rw [zmodTwoProdLine_def, isSimpleMap_span_singleton_iff hv]
  push Not
  exact Submodule.mem_span_singleton_self ((1 : ZMod 2), (0 : ZMod 2))

/-- Concrete counting witness: there are exactly $2$ simple linear maps from
$\mathbb{F}_2 \cdot (1, 0)$ into $\mathbb{F}_2 \times \mathbb{F}_2$. -/
theorem card_isSimpleMap_zmodTwoProdLine :
    Nat.card {T : zmodTwoProdLine →ₗ[ZMod 2] (ZMod 2 × ZMod 2) // zmodTwoProdLine.IsSimpleMap T} =
      2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := fun h ↦ one_ne_zero (congr_arg Prod.fst h)
  rw [card_isSimpleMap]
  have hline : Module.finrank (ZMod 2) zmodTwoProdLine = 1 :=
    finrank_span_singleton hv
  have hamb : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hline, hamb, Nat.card_zmod]
  norm_num

end Submodule
