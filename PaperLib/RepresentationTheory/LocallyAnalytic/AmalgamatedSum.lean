module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Binary and Indexed Amalgamated Sums of Representations

This module develops binary amalgamated sums (pushouts) $W_1 \oplus_V W_2$, indexed amalgamated sums
(wide pushouts) $\bigoplus_{j \in \iota, V} W_j$, short exact sequences of $G$-intertwining maps,
and the five-lemma wide pushout extension equivalence for $E$-linear monoid representations.

## Main declarations

* `Representation.amalgRelSubmodule`, `Representation.AmalgamatedSum`,
  `Representation.amalgamatedSum`, `Representation.amalgamatedInl`,
  `Representation.amalgamatedInr`, `Representation.amalgamatedDesc`,
  `Representation.amalgamatedCokernelEquiv`: binary pushout $W_1 \oplus_V W_2$, cocone descent, and
  $(W_1 \oplus_V W_2) / \mathrm{im}(\mathrm{inl}) \simeq_{E[G]} W_2 / \mathrm{im}(i_2)$.
* `Representation.directSumSumLinearMap`, `Representation.indexedAmalgRelSubmodule`,
  `Representation.IndexedAmalgamatedSum`, `Representation.indexedAmalgamatedSum`,
  `Representation.indexedAmalgamatedInl`, `Representation.indexedAmalgamatedDesc`,
  `Representation.indexedAmalgamatedCokernelEquiv`: summation map $\Sigma_V$, wide pushout
  $\bigoplus_{j \in \iota, V} W_j$, cocone descent, and cokernel direct-sum isomorphism.
* `Representation.IntertwiningMap.IsShortExact`, `Representation.indexedAmalgamatedExtensionEquiv`,
  `Representation.IntertwiningMap.exists_nontrivial_isShortExact`,
  `Representation.IntertwiningMap.exists_nontrivial_not_isShortExact`: short exact intertwining
  sequences, five-lemma extension isomorphism, and unipotent shear witnesses on $E \times E$.
-/

public section

namespace Representation

open DirectSum

section BinaryAmalgamatedSum

variable {E G V W₁ W₂ U : Type*} [CommRing E] [Monoid G]
  [AddCommGroup V] [Module E V] [AddCommGroup W₁] [Module E W₁]
  [AddCommGroup W₂] [Module E W₂] [AddCommGroup U] [Module E U]
  {ρ : Representation E G V} {σ₁ : Representation E G W₁}
  {σ₂ : Representation E G W₂} {τ : Representation E G U}

/-- Relation submodule $R_{i_1, i_2} = \mathrm{im}((i_1, -i_2) : V \to W_1 \times W_2) \le
W_1 \times W_2$ of $i_1 : V \to W_1$ and $i_2 : V \to W_2$. -/
def amalgRelSubmodule (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    Submodule E (W₁ × W₂) := LinearMap.range (i₁.toLinearMap.prod (-i₂.toLinearMap))

lemma amalgRelSubmodule_def (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    amalgRelSubmodule i₁ i₂ = LinearMap.range (i₁.toLinearMap.prod (-i₂.toLinearMap)) := by
  rw [amalgRelSubmodule]

lemma mem_amalgRelSubmodule_iff (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂) {p : W₁ × W₂} :
    p ∈ amalgRelSubmodule i₁ i₂ ↔ ∃ v : V, (i₁ v, -i₂ v) = p := by
  rw [amalgRelSubmodule_def]; rfl

/-- $G$-invariance of $R_{i_1, i_2}$ under $\sigma_1 \times \sigma_2$. -/
theorem le_comap_amalgRelSubmodule (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) (g : G) :
    amalgRelSubmodule i₁ i₂ ≤ (amalgRelSubmodule i₁ i₂).comap ((σ₁.prod σ₂) g) := by
  rw [amalgRelSubmodule_def]; exact fun _ hw ↦ (i₁.prod (-i₂)).range.apply_mem_toSubmodule g hw

/-- Underlying $E$-module carrier $(W_1 \times W_2) / R_{i_1, i_2}$ of $W_1 \oplus_V W_2$. -/
abbrev AmalgamatedSum (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) : Type _ :=
  (W₁ × W₂) ⧸ amalgRelSubmodule i₁ i₂

/-- Binary amalgamated sum representation $\sigma_1 \oplus_\rho \sigma_2$ on $W_1 \oplus_V W_2$. -/
noncomputable def amalgamatedSum (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    Representation E G (AmalgamatedSum i₁ i₂) :=
  (σ₁.prod σ₂).quotient (amalgRelSubmodule i₁ i₂) (le_comap_amalgRelSubmodule i₁ i₂)

lemma amalgamatedSum_def (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    amalgamatedSum i₁ i₂ = (σ₁.prod σ₂).quotient (amalgRelSubmodule i₁ i₂)
      (le_comap_amalgRelSubmodule i₁ i₂) := by rw [amalgamatedSum]

@[simp, grind =] lemma amalgamatedSum_mk (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂)
    (g : G) (p : W₁ × W₂) : amalgamatedSum i₁ i₂ g (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (σ₁ g p.1, σ₂ g p.2) := by rw [amalgamatedSum_def]; rfl

/-- Left canonical $G$-intertwining inclusion $\mathrm{inl} : W_1 \to W_1 \oplus_V W_2$. -/
noncomputable def amalgamatedInl (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    σ₁.IntertwiningMap (amalgamatedSum i₁ i₂) :=
  ⟨(amalgRelSubmodule i₁ i₂).mkQ.comp (LinearMap.inl E W₁ W₂), fun g ↦ LinearMap.ext fun w₁ ↦ by
    change Submodule.Quotient.mk (σ₁ g w₁, 0) = amalgamatedSum i₁ i₂ g (Submodule.Quotient.mk _)
    simp⟩

lemma amalgamatedInl_def (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    (amalgamatedInl i₁ i₂).toLinearMap =
      (amalgRelSubmodule i₁ i₂).mkQ.comp (.inl E W₁ W₂) := by rw [amalgamatedInl]

@[simp, grind =] lemma amalgamatedInl_apply (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂) (w₁ : W₁) :
    amalgamatedInl i₁ i₂ w₁ = Submodule.Quotient.mk (w₁, 0) := by
  change (amalgamatedInl i₁ i₂).toLinearMap w₁ = _; rw [amalgamatedInl_def]; rfl

/-- Right canonical $G$-intertwining inclusion $\mathrm{inr} : W_2 \to W_1 \oplus_V W_2$. -/
noncomputable def amalgamatedInr (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    σ₂.IntertwiningMap (amalgamatedSum i₁ i₂) :=
  ⟨(amalgRelSubmodule i₁ i₂).mkQ.comp (LinearMap.inr E W₁ W₂), fun g ↦ LinearMap.ext fun w₂ ↦ by
    change Submodule.Quotient.mk (0, σ₂ g w₂) = amalgamatedSum i₁ i₂ g (Submodule.Quotient.mk _)
    simp⟩

lemma amalgamatedInr_def (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    (amalgamatedInr i₁ i₂).toLinearMap =
      (amalgRelSubmodule i₁ i₂).mkQ.comp (.inr E W₁ W₂) := by rw [amalgamatedInr]

@[simp, grind =] lemma amalgamatedInr_apply (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂) (w₂ : W₂) :
    amalgamatedInr i₁ i₂ w₂ = Submodule.Quotient.mk (0, w₂) := by
  change (amalgamatedInr i₁ i₂).toLinearMap w₂ = _; rw [amalgamatedInr_def]; rfl

/-- Pushout square commutativity: $\mathrm{inl} \circ i_1 = \mathrm{inr} \circ i_2$. -/
@[simp, grind =] theorem amalgamatedInl_comp_eq (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂) :
    (amalgamatedInl i₁ i₂).comp i₁ = (amalgamatedInr i₁ i₂).comp i₂ := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro v
  change amalgamatedInl i₁ i₂ (i₁ v) = amalgamatedInr i₁ i₂ (i₂ v)
  rw [amalgamatedInl_apply, amalgamatedInr_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero, mem_amalgRelSubmodule_iff]
  exact ⟨v, by ext <;> simp⟩

/-- Elementwise pushout commutativity: $\mathrm{inl}(i_1(v)) = \mathrm{inr}(i_2(v))$. -/
@[grind =] theorem amalgamatedInl_apply_eq_inr (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂) (v : V) :
    amalgamatedInl i₁ i₂ (i₁ v) = amalgamatedInr i₁ i₂ (i₂ v) :=
  DFunLike.congr_fun (amalgamatedInl_comp_eq i₁ i₂) v

/-- Injectivity of $i_2 : V \to W_2$ implies injectivity of $\mathrm{inl}$. -/
theorem amalgamatedInl_injective_of_injective (i₁ : ρ.IntertwiningMap σ₁)
    {i₂ : ρ.IntertwiningMap σ₂} (hi₂ : Function.Injective i₂) :
    Function.Injective (amalgamatedInl i₁ i₂) := by
  intro x y hxy
  rw [← sub_eq_zero, ← map_sub, amalgamatedInl_apply, Submodule.Quotient.mk_eq_zero,
    mem_amalgRelSubmodule_iff] at hxy
  rcases hxy with ⟨v, hv⟩
  have hv0 : v = 0 := hi₂ ((neg_eq_zero.mp (congrArg Prod.snd hv)).trans (map_zero i₂).symm)
  have hv1 : i₁ v = x - y := congrArg Prod.fst hv
  rw [hv0, map_zero] at hv1; exact sub_eq_zero.mp hv1.symm

/-- Injectivity of $i_1 : V \to W_1$ implies injectivity of $\mathrm{inr}$. -/
theorem amalgamatedInr_injective_of_injective {i₁ : ρ.IntertwiningMap σ₁}
    (hi₁ : Function.Injective i₁) (i₂ : ρ.IntertwiningMap σ₂) :
    Function.Injective (amalgamatedInr i₁ i₂) := by
  intro x y hxy
  rw [← sub_eq_zero, ← map_sub, amalgamatedInr_apply, Submodule.Quotient.mk_eq_zero,
    mem_amalgRelSubmodule_iff] at hxy
  rcases hxy with ⟨v, hv⟩
  have hv0 : v = 0 := hi₁ ((congrArg Prod.fst hv).trans (map_zero i₁).symm)
  have hv2 : -i₂ v = x - y := congrArg Prod.snd hv
  rw [hv0, map_zero, neg_zero] at hv2; exact sub_eq_zero.mp hv2.symm

/-- Universal cocone descent for $W_1 \oplus_V W_2$: compatible $G$-intertwining maps
$g_1 : W_1 \to U$ and $g_2 : W_2 \to U$ ($g_1 \circ i_1 = g_2 \circ i_2$) descend to
$\Phi : W_1 \oplus_V W_2 \to U$, $[(w_1, w_2)] \mapsto g_1(w_1) + g_2(w_2)$. -/
noncomputable def amalgamatedDesc (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂)
    (g₁ : σ₁.IntertwiningMap τ) (g₂ : σ₂.IntertwiningMap τ) (hcomp : g₁.comp i₁ = g₂.comp i₂) :
    (amalgamatedSum i₁ i₂).IntertwiningMap τ where
  toLinearMap := (amalgRelSubmodule i₁ i₂).liftQ (g₁.toLinearMap.coprod g₂.toLinearMap) (by
    intro p hp; rcases (mem_amalgRelSubmodule_iff i₁ i₂).mp hp with ⟨v, rfl⟩
    have hv : g₁ (i₁ v) = g₂ (i₂ v) := DFunLike.congr_fun hcomp v
    rw [LinearMap.mem_ker]; change g₁ (i₁ v) + g₂ (-i₂ v) = 0
    rw [map_neg, hv, add_neg_cancel])
  isIntertwining' g := LinearMap.ext fun q ↦ by
    obtain ⟨⟨w₁, w₂⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, amalgamatedSum_mk, Submodule.liftQ_apply,
      LinearMap.coprod_apply, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun (g₁.isIntertwining' g) w₁)
      (LinearMap.congr_fun (g₂.isIntertwining' g) w₂)

@[simp, grind =] lemma amalgamatedDesc_mk (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂)
    (g₁ : σ₁.IntertwiningMap τ) (g₂ : σ₂.IntertwiningMap τ) (hcomp : g₁.comp i₁ = g₂.comp i₂)
    (w₁ : W₁) (w₂ : W₂) :
    amalgamatedDesc i₁ i₂ g₁ g₂ hcomp (Submodule.Quotient.mk (w₁, w₂)) = g₁ w₁ + g₂ w₂ := by
  rw [amalgamatedDesc]; rfl

@[simp, grind =] lemma amalgamatedDesc_comp_inl (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂)
    (g₁ : σ₁.IntertwiningMap τ) (g₂ : σ₂.IntertwiningMap τ) (hcomp : g₁.comp i₁ = g₂.comp i₂) :
    (amalgamatedDesc i₁ i₂ g₁ g₂ hcomp).comp (amalgamatedInl i₁ i₂) = g₁ := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro w₁
  change amalgamatedDesc i₁ i₂ g₁ g₂ hcomp (amalgamatedInl i₁ i₂ w₁) = g₁ w₁
  rw [amalgamatedInl_apply, amalgamatedDesc_mk, map_zero, add_zero]

@[simp, grind =] lemma amalgamatedDesc_comp_inr (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂)
    (g₁ : σ₁.IntertwiningMap τ) (g₂ : σ₂.IntertwiningMap τ) (hcomp : g₁.comp i₁ = g₂.comp i₂) :
    (amalgamatedDesc i₁ i₂ g₁ g₂ hcomp).comp (amalgamatedInr i₁ i₂) = g₂ := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro w₂
  change amalgamatedDesc i₁ i₂ g₁ g₂ hcomp (amalgamatedInr i₁ i₂ w₂) = g₂ w₂
  rw [amalgamatedInr_apply, amalgamatedDesc_mk, map_zero, zero_add]

/-- Uniqueness of universal cocone descent from $W_1 \oplus_V W_2$: any $G$-intertwining map
$\Phi : W_1 \oplus_V W_2 \to U$ with $\Phi \circ \mathrm{inl} = g_1$ and
$\Phi \circ \mathrm{inr} = g_2$ equals `amalgamatedDesc i₁ i₂ g₁ g₂ hcomp`. -/
theorem amalgamatedDesc_unique {i₁ : ρ.IntertwiningMap σ₁} {i₂ : ρ.IntertwiningMap σ₂}
    {g₁ : σ₁.IntertwiningMap τ} {g₂ : σ₂.IntertwiningMap τ} (hcomp : g₁.comp i₁ = g₂.comp i₂)
    {Φ : (amalgamatedSum i₁ i₂).IntertwiningMap τ}
    (h₁ : Φ.comp (amalgamatedInl i₁ i₂) = g₁) (h₂ : Φ.comp (amalgamatedInr i₁ i₂) = g₂) :
    Φ = amalgamatedDesc i₁ i₂ g₁ g₂ hcomp := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro q
  obtain ⟨⟨w₁, w₂⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  have hdecomp : (Submodule.Quotient.mk (p := amalgRelSubmodule i₁ i₂) (w₁, w₂)) =
      amalgamatedInl i₁ i₂ w₁ + amalgamatedInr i₁ i₂ w₂ := by
    rw [amalgamatedInl_apply, amalgamatedInr_apply, ← Submodule.Quotient.mk_add]; simp
  change Φ (Submodule.Quotient.mk (w₁, w₂)) =
    amalgamatedDesc i₁ i₂ g₁ g₂ hcomp (Submodule.Quotient.mk (w₁, w₂))
  rw [amalgamatedDesc_mk, hdecomp, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun h₁ w₁) (DFunLike.congr_fun h₂ w₂)

/-- Universal property of $W_1 \oplus_V W_2$: for compatible $G$-intertwining maps
$g_1 : W_1 \to U$ and $g_2 : W_2 \to U$ ($g_1 \circ i_1 = g_2 \circ i_2$), there exists a unique
$G$-intertwining map $\Phi : W_1 \oplus_V W_2 \to U$ with $\Phi \circ \mathrm{inl} = g_1$ and
$\Phi \circ \mathrm{inr} = g_2$. -/
theorem existsUnique_amalgamatedIntertwiningMap
    (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂)
    (g₁ : σ₁.IntertwiningMap τ) (g₂ : σ₂.IntertwiningMap τ) (hcomp : g₁.comp i₁ = g₂.comp i₂) :
    ∃! Φ : (amalgamatedSum i₁ i₂).IntertwiningMap τ,
      Φ.comp (amalgamatedInl i₁ i₂) = g₁ ∧ Φ.comp (amalgamatedInr i₁ i₂) = g₂ :=
  ⟨amalgamatedDesc i₁ i₂ g₁ g₂ hcomp,
    ⟨amalgamatedDesc_comp_inl i₁ i₂ g₁ g₂ hcomp, amalgamatedDesc_comp_inr i₁ i₂ g₁ g₂ hcomp⟩,
    fun _ h ↦ amalgamatedDesc_unique hcomp h.1 h.2⟩

/-- Canonical $G$-representation cokernel isomorphism
$(W_1 \oplus_V W_2) / \mathrm{im}(\mathrm{inl}) \simeq_{E[G]} W_2 / \mathrm{im}(i_2)$ induced by
$\mathrm{inr} : W_2 \to W_1 \oplus_V W_2$. -/
noncomputable def amalgamatedCokernelEquiv
    (i₁ : ρ.IntertwiningMap σ₁) (i₂ : ρ.IntertwiningMap σ₂) :
    ((amalgamatedSum i₁ i₂).quotient (amalgamatedInl i₁ i₂).range.toSubmodule
      fun g _ hw ↦ (amalgamatedInl i₁ i₂).range.apply_mem_toSubmodule g hw).Equiv
      (σ₂.quotient i₂.range.toSubmodule fun g _ hw ↦ i₂.range.apply_mem_toSubmodule g hw) := by
  let σ₂Q := σ₂.quotient i₂.range.toSubmodule fun g _ hw ↦ i₂.range.apply_mem_toSubmodule g hw
  let q₂ : σ₂.IntertwiningMap σ₂Q := ⟨i₂.range.toSubmodule.mkQ, fun _ ↦ rfl⟩
  have hcomp0 : (0 : σ₁.IntertwiningMap σ₂Q).comp i₁ = q₂.comp i₂ := by
    apply IntertwiningMap.ext; apply LinearMap.ext; intro v
    change (0 : W₂ ⧸ i₂.range.toSubmodule) = i₂.range.toSubmodule.mkQ (i₂ v)
    exact ((Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ v)).symm
  let desc := amalgamatedDesc i₁ i₂ 0 q₂ hcomp0
  let inlRange := (amalgamatedInl i₁ i₂).range.toSubmodule
  let fwd : (AmalgamatedSum i₁ i₂ ⧸ inlRange) →ₗ[E] (W₂ ⧸ i₂.range.toSubmodule) :=
    inlRange.liftQ desc.toLinearMap fun _ ⟨w₁, hw₁⟩ ↦
      hw₁ ▸ DFunLike.congr_fun (amalgamatedDesc_comp_inl i₁ i₂ 0 q₂ hcomp0) w₁
  let bwd : (W₂ ⧸ i₂.range.toSubmodule) →ₗ[E] (AmalgamatedSum i₁ i₂ ⧸ inlRange) :=
    i₂.range.toSubmodule.liftQ (inlRange.mkQ.comp (amalgamatedInr i₁ i₂).toLinearMap) (by
      rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]
      change inlRange.mkQ (amalgamatedInr i₁ i₂ (i₂ v)) = 0
      rw [← amalgamatedInl_apply_eq_inr i₁ i₂ v, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self (amalgamatedInl i₁ i₂).toLinearMap (i₁ v))
  refine .mk (LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun q ↦ by
        obtain ⟨w₂, rfl⟩ := Submodule.mkQ_surjective _ q
        exact DFunLike.congr_fun (amalgamatedDesc_comp_inr i₁ i₂ 0 q₂ hcomp0) w₂)
      (LinearMap.ext fun q ↦ by
        obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
        obtain ⟨⟨w₁, w₂⟩, rfl⟩ := Submodule.mkQ_surjective _ p
        have hw : (amalgRelSubmodule i₁ i₂).mkQ (w₁, w₂) =
            amalgamatedInl i₁ i₂ w₁ + amalgamatedInr i₁ i₂ w₂ := by
          change Submodule.Quotient.mk (w₁, w₂) = _
          rw [amalgamatedInl_apply, amalgamatedInr_apply, ← Submodule.Quotient.mk_add]; simp
        have hmem : amalgamatedInl i₁ i₂ w₁ ∈ inlRange :=
          LinearMap.mem_range_self (amalgamatedInl i₁ i₂).toLinearMap w₁
        have hmk : inlRange.mkQ ((amalgRelSubmodule i₁ i₂).mkQ (w₁, w₂)) =
            inlRange.mkQ (amalgamatedInr i₁ i₂ w₂) := by
          rw [hw, map_add, Submodule.mkQ_apply (p := inlRange),
            (Submodule.Quotient.mk_eq_zero _).mpr hmem, zero_add]
        change bwd (fwd (inlRange.mkQ ((amalgRelSubmodule i₁ i₂).mkQ (w₁, w₂)))) =
          inlRange.mkQ ((amalgRelSubmodule i₁ i₂).mkQ (w₁, w₂))
        rw [hmk]
        have hd : desc (amalgamatedInr i₁ i₂ w₂) = q₂ w₂ :=
          DFunLike.congr_fun (amalgamatedDesc_comp_inr i₁ i₂ 0 q₂ hcomp0) w₂
        change bwd (desc (amalgamatedInr i₁ i₂ w₂)) = inlRange.mkQ (amalgamatedInr i₁ i₂ w₂)
        rw [hd]; rfl))
    fun g ↦ LinearMap.ext fun q ↦ by
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
      exact LinearMap.congr_fun (desc.isIntertwining' g) p

@[simp, grind =] lemma amalgamatedCokernelEquiv_symm_apply_mk (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂) (w₂ : W₂) :
    (amalgamatedCokernelEquiv i₁ i₂).symm (Submodule.Quotient.mk w₂) =
      Submodule.Quotient.mk (amalgamatedInr i₁ i₂ w₂) := by rw [amalgamatedCokernelEquiv]; rfl

@[simp, grind =] lemma amalgamatedCokernelEquiv_apply_mk (i₁ : ρ.IntertwiningMap σ₁)
    (i₂ : ρ.IntertwiningMap σ₂) (w₁ : W₁) (w₂ : W₂) :
    amalgamatedCokernelEquiv i₁ i₂ (Submodule.Quotient.mk (Submodule.Quotient.mk (w₁, w₂))) =
      Submodule.Quotient.mk w₂ := by
  apply EquivLike.injective (amalgamatedCokernelEquiv i₁ i₂).symm
  rw [Equiv.symm_apply_apply, amalgamatedCokernelEquiv_symm_apply_mk, amalgamatedInr_apply]
  have hmem : amalgamatedInl i₁ i₂ w₁ ∈ (amalgamatedInl i₁ i₂).range.toSubmodule :=
    LinearMap.mem_range_self (amalgamatedInl i₁ i₂).toLinearMap w₁
  have hq : (Submodule.Quotient.mk (p := amalgRelSubmodule i₁ i₂) (w₁, w₂)) =
      amalgamatedInl i₁ i₂ w₁ + Submodule.Quotient.mk (0, w₂) := by
    rw [amalgamatedInl_apply, ← Submodule.Quotient.mk_add]; simp
  rw [hq, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hmem, zero_add]

end BinaryAmalgamatedSum

section DirectSumSum

variable (ι E V : Type*) [DecidableEq ι] [CommRing E] [AddCommGroup V] [Module E V]

/-- Summation map $\Sigma_V : \bigoplus_{j \in \iota} V \to V$, $(v_j) \mapsto \sum_j v_j$. -/
def directSumSumLinearMap : (⨁ _ : ι, V) →ₗ[E] V := DirectSum.toModule E ι V fun _ ↦ LinearMap.id

lemma directSumSumLinearMap_def :
    directSumSumLinearMap ι E V = toModule E ι V fun _ ↦ LinearMap.id := by
  rw [directSumSumLinearMap]

variable {ι E V} in
@[simp, grind =] lemma directSumSumLinearMap_lof (j : ι) (v : V) :
    directSumSumLinearMap ι E V (DirectSum.lof E ι (fun _ ↦ V) j v) = v := by
  rw [directSumSumLinearMap_def, DirectSum.toModule_lof, LinearMap.id_apply]

end DirectSumSum

section IndexedAmalgamatedSum

variable {ι E G V U : Type*} [DecidableEq ι] [CommRing E] [Monoid G]
  [AddCommGroup V] [Module E V] [AddCommGroup U] [Module E U]
  {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module E (W j)]
  {ρ : Representation E G V} {σ : ∀ j, Representation E G (W j)} {τ : Representation E G U}

/-- Amalgamation relation submodule $R_{(f_j)} = (\bigoplus_{j \in \iota} f_j)(\ker \Sigma_V) \le
\bigoplus_{j \in \iota} W_j$ along $f_j : V \to W_j$. -/
def indexedAmalgRelSubmodule (f : ∀ j, ρ.IntertwiningMap (σ j)) : Submodule E (⨁ j, W j) :=
  (LinearMap.ker (directSumSumLinearMap ι E V)).map (DirectSum.lmap fun j ↦ (f j).toLinearMap)

lemma indexedAmalgRelSubmodule_def (f : ∀ j, ρ.IntertwiningMap (σ j)) :
    indexedAmalgRelSubmodule f = (LinearMap.ker (directSumSumLinearMap ι E V)).map
      (DirectSum.lmap fun j ↦ (f j).toLinearMap) := by rw [indexedAmalgRelSubmodule]

lemma mem_indexedAmalgRelSubmodule_iff (f : ∀ j, ρ.IntertwiningMap (σ j))
    {y : ⨁ j, W j} :
    y ∈ indexedAmalgRelSubmodule f ↔ ∃ x : ⨁ _ : ι, V,
      directSumSumLinearMap ι E V x = 0 ∧ DirectSum.lmap (fun j ↦ (f j).toLinearMap) x = y := by
  rw [indexedAmalgRelSubmodule_def]; rfl

/-- $G$-invariance of $R_{(f_j)}$ under $\bigoplus_{j \in \iota} \sigma_j$. -/
theorem le_comap_indexedAmalgRelSubmodule (f : ∀ j, ρ.IntertwiningMap (σ j)) (g : G) :
    indexedAmalgRelSubmodule f ≤
      (indexedAmalgRelSubmodule f).comap (Representation.directSum σ g) := by
  intro y hy; rcases (mem_indexedAmalgRelSubmodule_iff f).mp hy with ⟨x, hx0, rfl⟩
  rw [Submodule.mem_comap, mem_indexedAmalgRelSubmodule_iff]
  refine ⟨DirectSum.lmap (fun _ ↦ ρ g) x, ?_, ?_⟩
  · have hcomp : (directSumSumLinearMap ι E V).comp (DirectSum.lmap fun _ ↦ ρ g) =
        (ρ g).comp (directSumSumLinearMap ι E V) := by ext j v; simp
    simpa [hx0] using LinearMap.congr_fun hcomp x
  · have hint : (DirectSum.lmap fun j ↦ (f j).toLinearMap).comp (DirectSum.lmap fun _ ↦ ρ g) =
        (DirectSum.lmap fun j ↦ σ j g).comp (DirectSum.lmap fun j ↦ (f j).toLinearMap) := by
      apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro v
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
      exact congrArg (DirectSum.lof E ι W j) (LinearMap.congr_fun ((f j).isIntertwining' g) v)
    exact LinearMap.congr_fun hint x

/-- Underlying $E$-module carrier $(\bigoplus_j W_j) / R_{(f_j)}$ of $\bigoplus_{j, V} W_j$. -/
abbrev IndexedAmalgamatedSum (f : ∀ j, ρ.IntertwiningMap (σ j)) : Type _ :=
  (⨁ j, W j) ⧸ indexedAmalgRelSubmodule f

/-- Indexed amalgamated sum representation on $\bigoplus_{j \in \iota, V} W_j$ along $f_j$. -/
noncomputable def indexedAmalgamatedSum (f : ∀ j, ρ.IntertwiningMap (σ j)) :
    Representation E G (IndexedAmalgamatedSum f) :=
  (Representation.directSum σ).quotient (indexedAmalgRelSubmodule f)
    (le_comap_indexedAmalgRelSubmodule f)

lemma indexedAmalgamatedSum_def (f : ∀ j, ρ.IntertwiningMap (σ j)) :
    indexedAmalgamatedSum f =
      (Representation.directSum σ).quotient (indexedAmalgRelSubmodule f)
        (le_comap_indexedAmalgRelSubmodule f) := by rw [indexedAmalgamatedSum]

@[simp, grind =] lemma indexedAmalgamatedSum_mk (f : ∀ j, ρ.IntertwiningMap (σ j)) (g : G)
    (x : ⨁ j, W j) : indexedAmalgamatedSum f g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (directSum σ g x) := by rw [indexedAmalgamatedSum_def]; rfl

/-- Canonical $G$-intertwining inclusion $\mathrm{inl}_{j_0} : W_{j_0} \to \bigoplus_{j, V} W_j$. -/
noncomputable def indexedAmalgamatedInl (f : ∀ j, ρ.IntertwiningMap (σ j)) (j₀ : ι) :
    (σ j₀).IntertwiningMap (indexedAmalgamatedSum f) :=
  ⟨(indexedAmalgRelSubmodule f).mkQ.comp (DirectSum.lof E ι W j₀), fun g ↦ LinearMap.ext fun w ↦ by
    change Submodule.Quotient.mk (DirectSum.lof E ι W j₀ (σ j₀ g w)) =
      indexedAmalgamatedSum f g (Submodule.Quotient.mk (DirectSum.lof E ι W j₀ w))
    rw [indexedAmalgamatedSum_mk]
    change _ = Submodule.Quotient.mk (DirectSum.lmap (fun j ↦ σ j g) (DirectSum.lof E ι W j₀ w))
    rw [DirectSum.lmap_lof]⟩

lemma indexedAmalgamatedInl_def (f : ∀ j, ρ.IntertwiningMap (σ j)) (j₀ : ι) :
    (indexedAmalgamatedInl f j₀).toLinearMap =
      (indexedAmalgRelSubmodule f).mkQ.comp (lof E ι W j₀) := by rw [indexedAmalgamatedInl]

@[simp, grind =] lemma indexedAmalgamatedInl_apply (f : ∀ j, ρ.IntertwiningMap (σ j)) (j₀ : ι)
    (w : W j₀) :
    indexedAmalgamatedInl f j₀ w = Submodule.Quotient.mk (DirectSum.lof E ι W j₀ w) := by
  change (indexedAmalgamatedInl f j₀).toLinearMap w = _; rw [indexedAmalgamatedInl_def]; rfl

/-- Wide pushout cocone commutativity: $\mathrm{inl}_i \circ f_i = \mathrm{inl}_j \circ f_j$. -/
theorem indexedAmalgamatedInl_comp_eq (f : ∀ j, ρ.IntertwiningMap (σ j)) (i j : ι) :
    (indexedAmalgamatedInl f i).comp (f i) = (indexedAmalgamatedInl f j).comp (f j) := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro v
  change indexedAmalgamatedInl f i (f i v) = indexedAmalgamatedInl f j (f j v)
  rw [indexedAmalgamatedInl_apply, indexedAmalgamatedInl_apply, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, mem_indexedAmalgRelSubmodule_iff]
  refine ⟨DirectSum.lof E ι (fun _ ↦ V) i v - DirectSum.lof E ι (fun _ ↦ V) j v, ?_, ?_⟩ <;> simp

/-- Elementwise wide pushout commutativity: $\mathrm{inl}_i(f_i(v)) = \mathrm{inl}_j(f_j(v))$. -/
theorem indexedAmalgamatedInl_apply_eq (f : ∀ j, ρ.IntertwiningMap (σ j)) (i j : ι) (v : V) :
    indexedAmalgamatedInl f i (f i v) = indexedAmalgamatedInl f j (f j v) :=
  DFunLike.congr_fun (indexedAmalgamatedInl_comp_eq f i j) v

/-- If every $f_j$ is injective, then every summand inclusion $\mathrm{inl}_{j_0}$ is injective. -/
theorem indexedAmalgamatedInl_injective {f : ∀ j, ρ.IntertwiningMap (σ j)}
    (hf : ∀ j, Function.Injective (f j)) (j₀ : ι) :
    Function.Injective (indexedAmalgamatedInl f j₀) := by
  intro w₁ w₂ hw
  rw [← sub_eq_zero, ← map_sub, indexedAmalgamatedInl_apply, Submodule.Quotient.mk_eq_zero,
    mem_indexedAmalgRelSubmodule_iff] at hw
  rcases hw with ⟨x, hx0, hmap⟩
  have hxj_zero : ∀ j ≠ j₀, x j = 0 := fun j hji ↦ hf j <| by
    have hj := DFunLike.congr_fun hmap j
    change f j (x j) = (DirectSum.lof E ι W j₀ (w₁ - w₂)) j at hj
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j₀ j _ hji] at hj; rwa [map_zero]
  have hx_eq : x = DirectSum.lof E ι (fun _ ↦ V) j₀ (x j₀) := by
    apply DFinsupp.ext; intro j
    by_cases hji : j = j₀
    · subst hji; simp
    · rw [hxj_zero j hji, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j₀ j _ hji]
  rw [hx_eq, directSumSumLinearMap_lof] at hx0
  have hj₀ := DFunLike.congr_fun hmap j₀
  change f j₀ (x j₀) = (DirectSum.lof E ι W j₀ (w₁ - w₂)) j₀ at hj₀
  rw [hx0, map_zero, DirectSum.lof_eq_of, DirectSum.of_eq_same] at hj₀
  exact sub_eq_zero.mp hj₀.symm

/-- If every $f_j$ is injective, then $\mathrm{inl}_{j_0} \circ f_{j_0}$ is injective. -/
theorem indexedAmalgamatedBase_injective {f : ∀ j, ρ.IntertwiningMap (σ j)}
    (hf : ∀ j, Function.Injective (f j)) (j₀ : ι) :
    Function.Injective ((indexedAmalgamatedInl f j₀).comp (f j₀)) :=
  (indexedAmalgamatedInl_injective hf j₀).comp (hf j₀)

/-- Universal cocone descent for $\bigoplus_{j \in \iota, V} W_j$ over a nonempty index type
$\iota$: compatible $G$-intertwining maps $q_j : W_j \to U$ ($q_i \circ f_i = q_j \circ f_j$)
descend to $\Psi : \bigoplus_{j \in \iota, V} W_j \to U$ with $\Psi \circ \mathrm{inl}_j = q_j$. -/
noncomputable def indexedAmalgamatedDesc [hι : Nonempty ι] (f : ∀ j, ρ.IntertwiningMap (σ j))
    (q : ∀ j, (σ j).IntertwiningMap τ) (hcomp : ∀ i j : ι, (q i).comp (f i) = (q j).comp (f j)) :
    (indexedAmalgamatedSum f).IntertwiningMap τ where
  toLinearMap := (indexedAmalgRelSubmodule f).liftQ
    (DirectSum.toModule E ι U fun j ↦ (q j).toLinearMap) (by
      rcases hι with ⟨i₀⟩; intro y hy
      rcases (mem_indexedAmalgRelSubmodule_iff f).mp hy with ⟨x, hx0, rfl⟩
      rw [LinearMap.mem_ker]
      have hlin : (DirectSum.toModule E ι U fun j ↦ (q j).toLinearMap).comp
            (DirectSum.lmap fun j ↦ (f j).toLinearMap) =
          ((q i₀).comp (f i₀)).toLinearMap.comp (directSumSumLinearMap ι E V) := by
        apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, toModule_lof,
          directSumSumLinearMap_lof]
        exact DFunLike.congr_fun (hcomp j i₀) v
      simpa [hx0] using LinearMap.congr_fun hlin x)
  isIntertwining' g := LinearMap.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, indexedAmalgamatedSum_mk,
      Submodule.liftQ_apply]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j w =>
      change (DirectSum.toModule E ι U fun j ↦ (q j).toLinearMap)
          (DirectSum.lmap (fun j ↦ σ j g) (DirectSum.lof E ι W j w)) =
        τ g ((DirectSum.toModule E ι U fun j ↦ (q j).toLinearMap) (DirectSum.lof E ι W j w))
      rw [DirectSum.lmap_lof, toModule_lof, toModule_lof]
      exact LinearMap.congr_fun ((q j).isIntertwining' g) w
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

@[simp, grind =] lemma indexedAmalgamatedDesc_mk [Nonempty ι] (f : ∀ j, ρ.IntertwiningMap (σ j))
    (q : ∀ j, (σ j).IntertwiningMap τ) (hcomp : ∀ i j : ι, (q i).comp (f i) = (q j).comp (f j))
    (x : ⨁ j, W j) :
    indexedAmalgamatedDesc f q hcomp (Submodule.Quotient.mk x) =
      DirectSum.toModule E ι U (fun j ↦ (q j).toLinearMap) x := by
  rw [indexedAmalgamatedDesc]; rfl

@[simp, grind =] lemma indexedAmalgamatedDesc_comp_inl [Nonempty ι]
    (f : ∀ j, ρ.IntertwiningMap (σ j))
    (q : ∀ j, (σ j).IntertwiningMap τ) (hcomp : ∀ i j : ι, (q i).comp (f i) = (q j).comp (f j))
    (j : ι) : (indexedAmalgamatedDesc f q hcomp).comp (indexedAmalgamatedInl f j) = q j := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro w
  change indexedAmalgamatedDesc f q hcomp (indexedAmalgamatedInl f j w) = q j w
  rw [indexedAmalgamatedInl_apply, indexedAmalgamatedDesc_mk, toModule_lof]; rfl

/-- Uniqueness of cocone descent from $\bigoplus_{j \in \iota, V} W_j$: any $G$-intertwining map
$\Psi$ with $\Psi \circ \mathrm{inl}_j = q_j$ equals `indexedAmalgamatedDesc f q hcomp`. -/
theorem indexedAmalgamatedDesc_unique [Nonempty ι] {f : ∀ j, ρ.IntertwiningMap (σ j)}
    {q : ∀ j, (σ j).IntertwiningMap τ} (hcomp : ∀ i j : ι, (q i).comp (f i) = (q j).comp (f j))
    {Ψ : (indexedAmalgamatedSum f).IntertwiningMap τ}
    (hΨ : ∀ j : ι, Ψ.comp (indexedAmalgamatedInl f j) = q j) :
    Ψ = indexedAmalgamatedDesc f q hcomp := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro z
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j w =>
    have hd : indexedAmalgamatedDesc f q hcomp (indexedAmalgamatedInl f j w) = q j w :=
      DFunLike.congr_fun (indexedAmalgamatedDesc_comp_inl f q hcomp j) w
    exact (DFunLike.congr_fun (hΨ j) w).trans hd.symm
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

/-- Universal property of $\bigoplus_{j \in \iota, V} W_j$ over nonempty $\iota$: for compatible
$G$-intertwining maps $q_j : W_j \to U$ ($q_i \circ f_i = q_j \circ f_j$), there exists a unique
$G$-intertwining map $\Psi : \bigoplus_{j \in \iota, V} W_j \to U$ with
$\Psi \circ \mathrm{inl}_j = q_j$ for every $j \in \iota$. -/
theorem existsUnique_indexedAmalgamatedIntertwiningMap [Nonempty ι]
    (f : ∀ j, ρ.IntertwiningMap (σ j)) (q : ∀ j, (σ j).IntertwiningMap τ)
    (hcomp : ∀ i j : ι, (q i).comp (f i) = (q j).comp (f j)) :
    ∃! Ψ : (indexedAmalgamatedSum f).IntertwiningMap τ,
      ∀ j : ι, Ψ.comp (indexedAmalgamatedInl f j) = q j :=
  ⟨indexedAmalgamatedDesc f q hcomp, indexedAmalgamatedDesc_comp_inl f q hcomp,
    fun _ hΨ ↦ indexedAmalgamatedDesc_unique hcomp hΨ⟩

/-- Canonical $G$-representation cokernel isomorphism
$(\bigoplus_{j \in \iota, V} W_j) / \mathrm{im}(\mathrm{inl}_{j_0} \circ f_{j_0}) \simeq_{E[G]}
\bigoplus_{j \in \iota} (W_j / \mathrm{im}(f_j))$ for any chosen base index $j_0 \in \iota$. -/
noncomputable def indexedAmalgamatedCokernelEquiv
    (f : ∀ j, ρ.IntertwiningMap (σ j)) (j₀ : ι) :
    ((indexedAmalgamatedSum f).quotient
      ((indexedAmalgamatedInl f j₀).comp (f j₀)).range.toSubmodule
      fun g _ hw ↦
        ((indexedAmalgamatedInl f j₀).comp (f j₀)).range.apply_mem_toSubmodule g hw).Equiv
      (Representation.directSum fun j ↦
        (σ j).quotient (f j).range.toSubmodule
          fun g _ hw ↦ (f j).range.apply_mem_toSubmodule g hw) := by
  let _ : Nonempty ι := ⟨j₀⟩
  let Q := fun j ↦ (W j) ⧸ (f j).range.toSubmodule
  let σQ : ∀ j, Representation E G (Q j) := fun j ↦
    (σ j).quotient (f j).range.toSubmodule fun g _ hw ↦ (f j).range.apply_mem_toSubmodule g hw
  let qMap : ∀ j, (σ j).IntertwiningMap (Representation.directSum σQ) := fun j ↦
    ⟨(DirectSum.lof E ι Q j).comp (f j).range.toSubmodule.mkQ, fun g ↦ LinearMap.ext fun w ↦ by
      change DirectSum.lof E ι Q j ((f j).range.toSubmodule.mkQ (σ j g w)) =
        DirectSum.lmap (fun k ↦ σQ k g) (DirectSum.lof E ι Q j ((f j).range.toSubmodule.mkQ w))
      rw [DirectSum.lmap_lof]; rfl⟩
  have hq : ∀ i j : ι, (qMap i).comp (f i) = (qMap j).comp (f j) := fun i j ↦ by
    apply IntertwiningMap.ext; apply LinearMap.ext; intro v
    have hi : (f i).range.toSubmodule.mkQ (f i v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
    have hj : (f j).range.toSubmodule.mkQ (f j v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
    change DirectSum.lof E ι Q i ((f i).range.toSubmodule.mkQ (f i v)) =
      DirectSum.lof E ι Q j ((f j).range.toSubmodule.mkQ (f j v))
    rw [hi, hj, map_zero, map_zero]
  let desc := indexedAmalgamatedDesc f qMap hq
  let baseRange := ((indexedAmalgamatedInl f j₀).comp (f j₀)).range.toSubmodule
  let fwd : (IndexedAmalgamatedSum f ⧸ baseRange) →ₗ[E] (⨁ j, Q j) :=
    baseRange.liftQ desc.toLinearMap (by
      rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]
      have hv : desc (indexedAmalgamatedInl f j₀ (f j₀ v)) = qMap j₀ (f j₀ v) :=
        DFunLike.congr_fun (indexedAmalgamatedDesc_comp_inl f qMap hq j₀) (f j₀ v)
      change desc (indexedAmalgamatedInl f j₀ (f j₀ v)) = 0; rw [hv]
      have hj₀ : (f j₀).range.toSubmodule.mkQ (f j₀ v) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩
      change DirectSum.lof E ι Q j₀ ((f j₀).range.toSubmodule.mkQ (f j₀ v)) = 0
      rw [hj₀, map_zero])
  let bwdComp : ∀ j, Q j →ₗ[E] (IndexedAmalgamatedSum f ⧸ baseRange) := fun j ↦
    (f j).range.toSubmodule.liftQ (baseRange.mkQ.comp (indexedAmalgamatedInl f j).toLinearMap)
      fun _ ⟨v, hv⟩ ↦ by
        rw [← hv, LinearMap.mem_ker]; change baseRange.mkQ (indexedAmalgamatedInl f j (f j v)) = 0
        rw [indexedAmalgamatedInl_apply_eq f j j₀ v, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨v, rfl⟩
  let bwd : (⨁ j, Q j) →ₗ[E] (IndexedAmalgamatedSum f ⧸ baseRange) :=
    DirectSum.toModule E ι _ bwdComp
  refine .mk (LinearEquiv.ofLinearMap fwd bwd
      (by
        apply DirectSum.linearMap_ext; intro j; apply LinearMap.ext; intro q
        obtain ⟨w₀, rfl⟩ := Submodule.mkQ_surjective _ q
        change fwd (bwd (DirectSum.lof E ι Q j ((f j).range.toSubmodule.mkQ w₀))) = _
        rw [toModule_lof]
        exact DFunLike.congr_fun (indexedAmalgamatedDesc_comp_inl f qMap hq j) w₀)
      (LinearMap.ext fun z ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
        obtain ⟨x₀, rfl⟩ := Submodule.mkQ_surjective _ x
        induction x₀ using DirectSum.induction_on with
        | zero => simp
        | of j w =>
          have hd : desc (indexedAmalgamatedInl f j w) = qMap j w :=
            DFunLike.congr_fun (indexedAmalgamatedDesc_comp_inl f qMap hq j) w
          change bwd (desc (indexedAmalgamatedInl f j w)) =
            baseRange.mkQ (indexedAmalgamatedInl f j w)
          rw [hd]; change bwd (DirectSum.lof E ι Q j ((f j).range.toSubmodule.mkQ w)) = _
          rw [toModule_lof]; rfl
        | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]))
    fun g ↦ LinearMap.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      exact LinearMap.congr_fun (desc.isIntertwining' g) x

@[simp, grind =] lemma indexedAmalgamatedCokernelEquiv_symm_lof_mk
    (f : ∀ j, ρ.IntertwiningMap (σ j)) (j₀ j : ι) (w : W j) :
    (indexedAmalgamatedCokernelEquiv f j₀).symm
      (DirectSum.lof E ι (fun k ↦ (W k) ⧸ (f k).range.toSubmodule) j (Submodule.Quotient.mk w)) =
      Submodule.Quotient.mk (indexedAmalgamatedInl f j w) := by
  rw [indexedAmalgamatedCokernelEquiv]
  change DirectSum.toModule E ι _ _
      (DirectSum.lof E ι (fun k ↦ (W k) ⧸ (f k).range.toSubmodule) j (Submodule.Quotient.mk w)) = _
  rw [toModule_lof]; rfl

@[simp, grind =] lemma indexedAmalgamatedCokernelEquiv_apply_mk_lof
    (f : ∀ j, ρ.IntertwiningMap (σ j)) (j₀ j : ι) (w : W j) :
    indexedAmalgamatedCokernelEquiv f j₀
      (Submodule.Quotient.mk (Submodule.Quotient.mk (DirectSum.lof E ι W j w))) =
      DirectSum.lof E ι (fun k ↦ (W k) ⧸ (f k).range.toSubmodule) j (Submodule.Quotient.mk w) := by
  apply EquivLike.injective (indexedAmalgamatedCokernelEquiv f j₀).symm
  rw [Equiv.symm_apply_apply, indexedAmalgamatedCokernelEquiv_symm_lof_mk,
    indexedAmalgamatedInl_apply]

end IndexedAmalgamatedSum

namespace IntertwiningMap

section ShortExact

variable {E G V W U V' W' U' : Type*} [CommRing E] [Monoid G]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] [AddCommGroup U] [Module E U]
  [AddCommGroup V'] [Module E V'] [AddCommGroup W'] [Module E W'] [AddCommGroup U'] [Module E U']
  {ρ : Representation E G V} {σ : Representation E G W} {τ : Representation E G U}
  {ρ' : Representation E G V'} {σ' : Representation E G W'} {τ' : Representation E G U'}

/-- A pair of $G$-intertwining maps $V \xrightarrow{i} W \xrightarrow{p} U$ is a *short exact
sequence of $G$-intertwining maps* if $i$ is injective, $p$ is surjective, and
$\ker p = \mathrm{im}\,i$ as $E$-submodules of $W$. -/
def IsShortExact (i : ρ.IntertwiningMap σ) (p : σ.IntertwiningMap τ) : Prop :=
  Function.Injective i ∧ Function.Surjective p ∧
    LinearMap.ker p.toLinearMap = LinearMap.range i.toLinearMap

lemma isShortExact_def (i : ρ.IntertwiningMap σ) (p : σ.IntertwiningMap τ) :
    IsShortExact i p = (Function.Injective i ∧ Function.Surjective p ∧
      LinearMap.ker p.toLinearMap = LinearMap.range i.toLinearMap) := by rw [IsShortExact]

@[simp, grind =] lemma isShortExact_iff (i : ρ.IntertwiningMap σ) (p : σ.IntertwiningMap τ) :
    IsShortExact i p ↔ Function.Injective i ∧ Function.Surjective p ∧
      LinearMap.ker p.toLinearMap = LinearMap.range i.toLinearMap := by rw [isShortExact_def]

/-- In a short exact sequence of $G$-intertwining maps $V \xrightarrow{i} W \xrightarrow{p} U$,
the left map $i$ is injective. -/
theorem IsShortExact.injective {i : ρ.IntertwiningMap σ} {p : σ.IntertwiningMap τ}
    (h : IsShortExact i p) : Function.Injective i := (isShortExact_iff i p).mp h |>.1

/-- In a short exact sequence of $G$-intertwining maps $V \xrightarrow{i} W \xrightarrow{p} U$,
the right map $p$ is surjective. -/
theorem IsShortExact.surjective {i : ρ.IntertwiningMap σ} {p : σ.IntertwiningMap τ}
    (h : IsShortExact i p) : Function.Surjective p := (isShortExact_iff i p).mp h |>.2.1

/-- In a short exact sequence of $G$-intertwining maps $V \xrightarrow{i} W \xrightarrow{p} U$,
the kernel of $p$ equals the range of $i$. -/
theorem IsShortExact.ker_eq_range {i : ρ.IntertwiningMap σ} {p : σ.IntertwiningMap τ}
    (h : IsShortExact i p) : LinearMap.ker p.toLinearMap = LinearMap.range i.toLinearMap :=
  (isShortExact_iff i p).mp h |>.2.2

/-- In a short exact sequence of $G$-intertwining maps $V \xrightarrow{i} W \xrightarrow{p} U$,
the composite $p \circ i$ is zero. -/
theorem IsShortExact.comp_eq_zero {i : ρ.IntertwiningMap σ} {p : σ.IntertwiningMap τ}
    (h : IsShortExact i p) : p.comp i = 0 := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro v
  change p.toLinearMap (i v) = 0; rw [← LinearMap.mem_ker, h.ker_eq_range]; exact ⟨v, rfl⟩

/-- Transfer of `IntertwiningMap.IsShortExact` along $G$-representation equivalences. -/
theorem IsShortExact.congr (eV : ρ.Equiv ρ') (eW : σ.Equiv σ') (eU : τ.Equiv τ')
    {i : ρ.IntertwiningMap σ} {p : σ.IntertwiningMap τ} (h : IsShortExact i p) :
    IsShortExact ((eW.toIntertwiningMap.comp i).comp eV.symm.toIntertwiningMap)
      ((eU.toIntertwiningMap.comp p).comp eW.symm.toIntertwiningMap) := by
  rw [isShortExact_iff]
  refine ⟨(eW.toLinearEquiv.injective.comp h.injective).comp eV.symm.toLinearEquiv.injective,
    (eU.toLinearEquiv.surjective.comp h.surjective).comp eW.symm.toLinearEquiv.surjective, ?_⟩
  ext w'
  simp only [LinearMap.mem_ker, LinearMap.mem_range, comp_toLinearMap, LinearMap.comp_apply,
    Equiv.coe_toLinearMap]
  change eU (p (eW.symm w')) = 0 ↔ ∃ v' : V', eW (i (eV.symm v')) = w'
  rw [map_eq_zero_iff eU eU.toLinearEquiv.injective]
  have hker : p (eW.symm w') = 0 ↔ eW.symm w' ∈ LinearMap.range i.toLinearMap := by
    rw [← h.ker_eq_range, LinearMap.mem_ker]; rfl
  rw [hker, LinearMap.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨eV v, by rw [eV.symm_apply_apply, show i v = eW.symm w' from hv,
      eW.apply_symm_apply]⟩,
    fun ⟨v', hv'⟩ ↦ ⟨eV.symm v', by change i (eV.symm v') = eW.symm w'; rw [← hv',
      eW.symm_apply_apply]⟩⟩

/-- Equivalence of `IntertwiningMap.IsShortExact` under $G$-representation equivalences. -/
theorem isShortExact_congr_iff (eV : ρ.Equiv ρ') (eW : σ.Equiv σ') (eU : τ.Equiv τ')
    (i : ρ.IntertwiningMap σ) (p : σ.IntertwiningMap τ) :
    IsShortExact ((eW.toIntertwiningMap.comp i).comp eV.symm.toIntertwiningMap)
      ((eU.toIntertwiningMap.comp p).comp eW.symm.toIntertwiningMap) ↔ IsShortExact i p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr eV eW eU⟩
  have h' := h.congr eV.symm eW.symm eU.symm
  have hi : ((eW.symm.toIntertwiningMap.comp
      ((eW.toIntertwiningMap.comp i).comp eV.symm.toIntertwiningMap)).comp
        eV.symm.symm.toIntertwiningMap) = i := IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)
  have hp : ((eU.symm.toIntertwiningMap.comp
      ((eU.toIntertwiningMap.comp p).comp eW.symm.toIntertwiningMap)).comp
        eW.symm.symm.toIntertwiningMap) = p := IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)
  rwa [hi, hp] at h'

end ShortExact

end IntertwiningMap

section FiveLemmaExtension

variable {ι E G V_base V_quot V_ext : Type*} [CommRing E] [Monoid G]
  [AddCommGroup V_base] [Module E V_base] [AddCommGroup V_quot] [Module E V_quot]
  {V_dir : ι → Type*} [∀ τ, AddCommGroup (V_dir τ)] [∀ τ, Module E (V_dir τ)]
  [AddCommGroup V_ext] [Module E V_ext]
  {ρ_base : Representation E G V_base} {Q : Representation E G V_quot}
  {σ_dir : ∀ τ, Representation E G (V_dir τ)} {σ_ext : Representation E G V_ext}

variable [DecidableEq ι]

/-- Five-lemma wide pushout extension equivalence: given $j_0 \in \iota$, short exact sequences
$0 \to \Sigma \xrightarrow{i_\tau} \Sigma_\tau \xrightarrow{\pi_\tau} Q \to 0$ ($\tau \in \iota$)
and $0 \to \Sigma \xrightarrow{i_{\mathrm{ext}}} \widetilde{\Sigma} \xrightarrow{\pi_{\mathrm{ext}}}
\bigoplus_{\tau \in \iota} Q \to 0$, and intertwining maps $\eta_\tau : \Sigma_\tau \to
\widetilde{\Sigma}$ with $\eta_\tau \circ i_\tau = i_{\mathrm{ext}}$ and
$\pi_{\mathrm{ext}}(\eta_\tau(w)) = e_\tau(\pi_\tau(w))$, the descended cocone map is a canonical
$G$-representation isomorphism $\bigoplus_{\tau \in \iota, \Sigma} \Sigma_\tau \simeq_{E[G]}
\widetilde{\Sigma}$. -/
noncomputable def indexedAmalgamatedExtensionEquiv (j₀ : ι)
    (i_dir : ∀ τ, ρ_base.IntertwiningMap (σ_dir τ)) (π_dir : ∀ τ, (σ_dir τ).IntertwiningMap Q)
    (i_ext : ρ_base.IntertwiningMap σ_ext) (η : ∀ τ, (σ_dir τ).IntertwiningMap σ_ext)
    (π_ext : σ_ext.IntertwiningMap (Representation.directSum fun _ : ι ↦ Q))
    (hdir : ∀ τ, IntertwiningMap.IsShortExact (i_dir τ) (π_dir τ))
    (hext : IntertwiningMap.IsShortExact i_ext π_ext) (hcomp : ∀ τ, (η τ).comp (i_dir τ) = i_ext)
    (hproj : ∀ τ w, π_ext (η τ w) = DirectSum.lof E ι (fun _ ↦ V_quot) τ (π_dir τ w)) :
    (indexedAmalgamatedSum i_dir).Equiv σ_ext := by
  let _ : Nonempty ι := ⟨j₀⟩
  have hcocone : ∀ τ₁ τ₂ : ι, (η τ₁).comp (i_dir τ₁) = (η τ₂).comp (i_dir τ₂) :=
    fun τ₁ τ₂ ↦ (hcomp τ₁).trans (hcomp τ₂).symm
  let Ψ := indexedAmalgamatedDesc i_dir η hcocone
  have hΨ_inl : ∀ τ w, Ψ (indexedAmalgamatedInl i_dir τ w) = η τ w :=
    fun τ w ↦ DFunLike.congr_fun (indexedAmalgamatedDesc_comp_inl i_dir η hcocone τ) w
  have hπ_Ψ : π_ext.toLinearMap.comp (Ψ.toLinearMap.comp (indexedAmalgRelSubmodule i_dir).mkQ) =
      DirectSum.lmap fun τ ↦ (π_dir τ).toLinearMap := by
    apply DirectSum.linearMap_ext; intro τ; apply LinearMap.ext; intro w
    simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
    change π_ext (Ψ (indexedAmalgamatedInl i_dir τ w)) =
      DirectSum.lof E ι (fun _ ↦ V_quot) τ (π_dir τ w)
    rw [hΨ_inl τ w, hproj τ w]
  have hinj : Function.Injective Ψ := by
    rw [← IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz; rw [LinearMap.mem_ker] at hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    have hπx : x ∈ LinearMap.ker (DirectSum.lmap fun τ ↦ (π_dir τ).toLinearMap) := by
      rw [LinearMap.mem_ker, ← LinearMap.congr_fun hπ_Ψ x]
      simp only [LinearMap.comp_apply, hz, map_zero]
    have hx_range : x ∈ LinearMap.range (DirectSum.lmap fun τ ↦ (i_dir τ).toLinearMap) := by
      simpa only [DirectSum.ker_lmap, DirectSum.range_lmap, fun τ ↦ (hdir τ).ker_eq_range]
        using hπx
    rcases hx_range with ⟨y₀, hy₀⟩
    have hdesc_y₀ : Ψ.toLinearMap ((indexedAmalgRelSubmodule i_dir).mkQ x) =
        i_ext (directSumSumLinearMap ι E V_base y₀) := by
      rw [← hy₀]
      have hcomp_base : Ψ.toLinearMap.comp ((indexedAmalgRelSubmodule i_dir).mkQ.comp
            (DirectSum.lmap fun τ ↦ (i_dir τ).toLinearMap)) =
          i_ext.toLinearMap.comp (directSumSumLinearMap ι E V_base) := by
        apply DirectSum.linearMap_ext; intro τ; apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, directSumSumLinearMap_lof]
        change Ψ (indexedAmalgamatedInl i_dir τ (i_dir τ v)) = i_ext v
        rw [hΨ_inl τ (i_dir τ v)]; exact DFunLike.congr_fun (hcomp τ) v
      exact LinearMap.congr_fun hcomp_base y₀
    have hsum0 : directSumSumLinearMap ι E V_base y₀ = 0 :=
      hext.injective (by rw [map_zero, ← hdesc_y₀]; exact hz)
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_indexedAmalgRelSubmodule_iff]
    exact ⟨y₀, hsum0, hy₀⟩
  have hsurj : Function.Surjective Ψ := fun u ↦ by
    rcases (DirectSum.lmap_surjective _).mpr (fun τ ↦ (hdir τ).surjective) (π_ext u) with ⟨x₁, hx₁⟩
    let z₁ : IndexedAmalgamatedSum i_dir := (indexedAmalgRelSubmodule i_dir).mkQ x₁
    have hproj_z₁ : π_ext (Ψ z₁) = π_ext u := by
      have happ := LinearMap.congr_fun hπ_Ψ x₁
      change π_ext (Ψ z₁) = (DirectSum.lmap fun τ ↦ (π_dir τ).toLinearMap) x₁ at happ
      exact happ.trans hx₁
    have hdiff_ker : u - Ψ z₁ ∈ LinearMap.ker π_ext.toLinearMap := by
      rw [LinearMap.mem_ker]; change π_ext (u - Ψ z₁) = 0; rw [map_sub, hproj_z₁, sub_self]
    rw [hext.ker_eq_range] at hdiff_ker; rcases hdiff_ker with ⟨v₀, hv₀⟩
    refine ⟨z₁ + indexedAmalgamatedInl i_dir j₀ (i_dir j₀ v₀), ?_⟩
    have hd₀ : η j₀ (i_dir j₀ v₀) = i_ext v₀ := DFunLike.congr_fun (hcomp j₀) v₀
    rw [map_add, hΨ_inl j₀ (i_dir j₀ v₀), hd₀, show i_ext v₀ = u - Ψ z₁ from hv₀, add_sub_cancel]
  exact Ψ.ofBijective ⟨hinj, hsurj⟩

lemma indexedAmalgamatedExtensionEquiv_def (j₀ : ι)
    (i_dir : ∀ τ, ρ_base.IntertwiningMap (σ_dir τ)) (π_dir : ∀ τ, (σ_dir τ).IntertwiningMap Q)
    (i_ext : ρ_base.IntertwiningMap σ_ext) (η : ∀ τ, (σ_dir τ).IntertwiningMap σ_ext)
    (π_ext : σ_ext.IntertwiningMap (Representation.directSum fun _ : ι ↦ Q))
    (hdir : ∀ τ, IntertwiningMap.IsShortExact (i_dir τ) (π_dir τ))
    (hext : IntertwiningMap.IsShortExact i_ext π_ext) (hcomp : ∀ τ, (η τ).comp (i_dir τ) = i_ext)
    (hproj : ∀ τ w, π_ext (η τ w) = DirectSum.lof E ι (fun _ ↦ V_quot) τ (π_dir τ w))
    (z : IndexedAmalgamatedSum i_dir) :
    indexedAmalgamatedExtensionEquiv j₀ i_dir π_dir i_ext η π_ext hdir hext hcomp hproj z =
      indexedAmalgamatedDesc (hι := ⟨j₀⟩) i_dir η
        (fun τ₁ τ₂ ↦ (hcomp τ₁).trans (hcomp τ₂).symm) z := by
  rw [indexedAmalgamatedExtensionEquiv]; rfl

@[simp, grind =] lemma indexedAmalgamatedExtensionEquiv_mk (j₀ : ι)
    (i_dir : ∀ τ, ρ_base.IntertwiningMap (σ_dir τ)) (π_dir : ∀ τ, (σ_dir τ).IntertwiningMap Q)
    (i_ext : ρ_base.IntertwiningMap σ_ext) (η : ∀ τ, (σ_dir τ).IntertwiningMap σ_ext)
    (π_ext : σ_ext.IntertwiningMap (Representation.directSum fun _ : ι ↦ Q))
    (hdir : ∀ τ, IntertwiningMap.IsShortExact (i_dir τ) (π_dir τ))
    (hext : IntertwiningMap.IsShortExact i_ext π_ext) (hcomp : ∀ τ, (η τ).comp (i_dir τ) = i_ext)
    (hproj : ∀ τ w, π_ext (η τ w) = DirectSum.lof E ι (fun _ ↦ V_quot) τ (π_dir τ w))
    (x : ⨁ τ, V_dir τ) :
    indexedAmalgamatedExtensionEquiv j₀ i_dir π_dir i_ext η π_ext hdir hext hcomp hproj
      (Submodule.Quotient.mk x) = DirectSum.toModule E ι V_ext (fun τ ↦ (η τ).toLinearMap) x := by
  let _ : Nonempty ι := ⟨j₀⟩; rw [indexedAmalgamatedExtensionEquiv_def, indexedAmalgamatedDesc_mk]

@[grind =] lemma indexedAmalgamatedExtensionEquiv_inl (j₀ : ι)
    (i_dir : ∀ τ, ρ_base.IntertwiningMap (σ_dir τ)) (π_dir : ∀ τ, (σ_dir τ).IntertwiningMap Q)
    (i_ext : ρ_base.IntertwiningMap σ_ext) (η : ∀ τ, (σ_dir τ).IntertwiningMap σ_ext)
    (π_ext : σ_ext.IntertwiningMap (Representation.directSum fun _ : ι ↦ Q))
    (hdir : ∀ τ, IntertwiningMap.IsShortExact (i_dir τ) (π_dir τ))
    (hext : IntertwiningMap.IsShortExact i_ext π_ext) (hcomp : ∀ τ, (η τ).comp (i_dir τ) = i_ext)
    (hproj : ∀ τ w, π_ext (η τ w) = DirectSum.lof E ι (fun _ ↦ V_quot) τ (π_dir τ w))
    (τ : ι) (w : V_dir τ) :
    indexedAmalgamatedExtensionEquiv j₀ i_dir π_dir i_ext η π_ext hdir hext hcomp hproj
      (indexedAmalgamatedInl i_dir τ w) = η τ w := by simp

@[simp, grind =] lemma indexedAmalgamatedExtensionEquiv_symm_apply_η (j₀ : ι)
    (i_dir : ∀ τ, ρ_base.IntertwiningMap (σ_dir τ)) (π_dir : ∀ τ, (σ_dir τ).IntertwiningMap Q)
    (i_ext : ρ_base.IntertwiningMap σ_ext) (η : ∀ τ, (σ_dir τ).IntertwiningMap σ_ext)
    (π_ext : σ_ext.IntertwiningMap (Representation.directSum fun _ : ι ↦ Q))
    (hdir : ∀ τ, IntertwiningMap.IsShortExact (i_dir τ) (π_dir τ))
    (hext : IntertwiningMap.IsShortExact i_ext π_ext) (hcomp : ∀ τ, (η τ).comp (i_dir τ) = i_ext)
    (hproj : ∀ τ w, π_ext (η τ w) = DirectSum.lof E ι (fun _ ↦ V_quot) τ (π_dir τ w))
    (τ : ι) (w : V_dir τ) :
    (indexedAmalgamatedExtensionEquiv j₀ i_dir π_dir i_ext η π_ext hdir hext hcomp hproj).symm
      (η τ w) = indexedAmalgamatedInl i_dir τ w := by
  rw [← indexedAmalgamatedExtensionEquiv_inl j₀ i_dir π_dir i_ext η π_ext hdir hext hcomp hproj τ w,
    Equiv.symm_apply_apply]

end FiveLemmaExtension

namespace IntertwiningMap

section UnipotentShearWitnesses

variable (E : Type*) [CommRing E]

/-- Unipotent shear action of `Multiplicative ℤ` on $E \times E$: $(x, y) \mapsto (x + n y, y)$. -/
def unipotentShearRep : Representation E (Multiplicative ℤ) (E × E) where
  toFun g :=
    { toFun p := (p.1 + (g.toAdd : E) * p.2, p.2)
      map_add' p q := by ext <;> simp [mul_add, add_add_add_comm]
      map_smul' c p := Prod.ext (by dsimp; ring) rfl }
  map_one' := LinearMap.ext fun p ↦ by ext <;> simp
  map_mul' g₁ g₂ := LinearMap.ext fun p ↦ by
    ext
    · change p.1 + ((g₁ * g₂).toAdd : E) * p.2 = p.1 + (g₂.toAdd : E) * p.2 + (g₁.toAdd : E) * p.2
      rw [toAdd_mul, Int.cast_add]; ring
    · rfl

@[simp, grind =] lemma unipotentShearRep_apply (g : Multiplicative ℤ) (p : E × E) :
    unipotentShearRep E g p = (p.1 + (g.toAdd : E) * p.2, p.2) := by rw [unipotentShearRep]; rfl

/-- Nontriviality of the unipotent shear action: $1 \cdot (0, 1) = (1, 1) \neq (0, 1)$. -/
theorem unipotentShearRep_nontrivial [Nontrivial E] :
    unipotentShearRep E (Multiplicative.ofAdd 1) (0, 1) ≠ (0, 1) := fun h ↦ by
  have h1 : (1 : E) = 0 := by have := congrArg Prod.fst h; simp at this
  exact one_ne_zero h1

/-- Left inclusion $i : E \to E \times E$, $x \mapsto (x, 0)$, into `unipotentShearRep E`. -/
def unipotentShearInl :
    (Representation.trivial E (Multiplicative ℤ) E).IntertwiningMap (unipotentShearRep E) :=
  ⟨LinearMap.inl E E E, fun _ ↦ LinearMap.ext fun x ↦ by ext <;> simp⟩

lemma unipotentShearInl_def : (unipotentShearInl E).toLinearMap = LinearMap.inl E E E := by
  rw [unipotentShearInl]

@[simp, grind =] lemma unipotentShearInl_apply (x : E) : unipotentShearInl E x = (x, 0) := by
  change (unipotentShearInl E).toLinearMap x = _; rw [unipotentShearInl_def]; rfl

/-- Right projection $p : E \times E \to E$, $(x, y) \mapsto y$, from `unipotentShearRep E`. -/
def unipotentShearSnd :
    (unipotentShearRep E).IntertwiningMap (Representation.trivial E (Multiplicative ℤ) E) :=
  ⟨LinearMap.snd E E E, fun _ ↦ LinearMap.ext fun p ↦ by simp⟩

lemma unipotentShearSnd_def : (unipotentShearSnd E).toLinearMap = LinearMap.snd E E E := by
  rw [unipotentShearSnd]

@[simp, grind =] lemma unipotentShearSnd_apply (p : E × E) : unipotentShearSnd E p = p.2 := by
  change (unipotentShearSnd E).toLinearMap p = _; rw [unipotentShearSnd_def]; rfl

/-- Short exactness of the unipotent shear extension $0 \to E \to E \times E \to E \to 0$. -/
theorem isShortExact_unipotentShear :
    IsShortExact (unipotentShearInl E) (unipotentShearSnd E) := by
  rw [isShortExact_iff, unipotentShearInl_def, unipotentShearSnd_def]
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(0, y), unipotentShearSnd_apply E (0, y)⟩,
    (LinearMap.range_inl E E E).symm⟩
  rw [unipotentShearInl_apply, unipotentShearInl_apply] at h; exact congrArg Prod.fst h

/-- Replacing the left inclusion by $0 : E \to E \times E$ violates short exactness. -/
theorem not_isShortExact_zero_unipotentShear [Nontrivial E] :
    ¬ IsShortExact (0 : (Representation.trivial E (Multiplicative ℤ) E).IntertwiningMap
      (unipotentShearRep E)) (unipotentShearSnd E) :=
  fun h ↦ one_ne_zero (h.injective (by simp))

/-- Over any nontrivial commutative ring $E$, there exists a short exact pair of intertwining maps
on nontrivial $E$-modules carrying a nontrivial action of `Multiplicative ℤ`. -/
theorem exists_nontrivial_isShortExact [Nontrivial E] :
    ∃ (i : (Representation.trivial E (Multiplicative ℤ) E).IntertwiningMap (unipotentShearRep E))
      (p : (unipotentShearRep E).IntertwiningMap (Representation.trivial E (Multiplicative ℤ) E)),
      (∃ g : Multiplicative ℤ, ∃ w : E × E, unipotentShearRep E g w ≠ w) ∧ IsShortExact i p :=
  ⟨unipotentShearInl E, unipotentShearSnd E,
    ⟨Multiplicative.ofAdd 1, (0, 1), unipotentShearRep_nontrivial E⟩,
    isShortExact_unipotentShear E⟩

/-- Over any nontrivial commutative ring $E$, there exists a non-short-exact pair of intertwining
maps on nontrivial $E$-modules carrying a nontrivial action of `Multiplicative ℤ`. -/
theorem exists_nontrivial_not_isShortExact [Nontrivial E] :
    ∃ (i : (Representation.trivial E (Multiplicative ℤ) E).IntertwiningMap (unipotentShearRep E))
      (p : (unipotentShearRep E).IntertwiningMap (Representation.trivial E (Multiplicative ℤ) E)),
      (∃ g : Multiplicative ℤ, ∃ w : E × E, unipotentShearRep E g w ≠ w) ∧ ¬ IsShortExact i p :=
  ⟨0, unipotentShearSnd E,
    ⟨Multiplicative.ofAdd 1, (0, 1), unipotentShearRep_nontrivial E⟩,
    not_isShortExact_zero_unipotentShear E⟩

end UnipotentShearWitnesses

end IntertwiningMap

end Representation

end
