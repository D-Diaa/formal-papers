module

public import PaperLib.Topology.Hyperspace.ChabautyOrbit.Basic

import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
import PaperLib.Topology.LocallyCompactGroupLie.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Commutator.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The Cotoral Subgroup Order and Cotoral Conjugacy-Class Partial Order

This module defines the **cotoral relation** $K \le_{\mathrm{ct}} H$ on subgroups and closed
subgroups of a topological group $G$, proves its transitivity on compact (and commutative) groups
via Pontryagin character separation, proves closedness of $\{K \in \mathrm{Sub}(G) \mid
K \le_{\mathrm{ct}} H\}$ via Van Dantzig's open-subgroup theorem, and establishes the induced
**cotoral partial order** `cotoralPartialOrder` on the Chabauty orbit space
`TopologicalGroup.ChabautyOrbitSpace G` using Poincaré recurrence of powers.

## Main declarations

- `Subgroup.IsCotoral`, `Subgroup.isCotoral_def`, `Subgroup.IsCotoral.refl`,
  `Subgroup.IsCotoral.antisymm`, `Subgroup.IsCotoral.map_continuousMulEquiv`,
  `Subgroup.IsCotoral.map_conj`, `Subgroup.isCotoral_iff_eq_of_finite`,
  `Subgroup.IsCotoral.trans_of_normal_of_isMulCommutative`,
  `Subgroup.IsCotoral.trans_of_isMulCommutative`, `Subgroup.IsCotoral.trans_of_compactSpace`.
- `TopologicalGroup.ChabautySubgroups.IsCotoral`,
  `TopologicalGroup.ChabautySubgroups.isCotoral_def`,
  `TopologicalGroup.ChabautySubgroups.isCotoral_iff`,
  `TopologicalGroup.ChabautySubgroups.IsCotoral.refl`,
  `TopologicalGroup.ChabautySubgroups.IsCotoral.antisymm`,
  `TopologicalGroup.ChabautySubgroups.IsCotoral.smul`,
  `TopologicalGroup.ChabautySubgroups.IsCotoral.trans`,
  `TopologicalGroup.ChabautySubgroups.IsCotoral.trans_of_isMulCommutative`,
  `TopologicalGroup.ChabautySubgroups.IsCotoral.mapIncl`,
  `TopologicalGroup.ChabautySubgroups.isClosed_setOf_isCotoral_right`.
- `TopologicalGroup.ChabautyOrbitSpace.IsCotoralClass`,
  `TopologicalGroup.ChabautyOrbitSpace.isCotoralClass_def`,
  `TopologicalGroup.ChabautyOrbitSpace.isCotoralClass_mk_iff`,
  `TopologicalGroup.ChabautyOrbitSpace.isCotoralClass_mk_iff_right`,
  `TopologicalGroup.ChabautyOrbitSpace.IsCotoralClass.refl`,
  `TopologicalGroup.ChabautyOrbitSpace.IsCotoralClass.trans`,
  `TopologicalGroup.ChabautyOrbitSpace.smul_eq_of_smul_le`,
  `TopologicalGroup.ChabautyOrbitSpace.IsCotoralClass.antisymm`,
  `TopologicalGroup.ChabautyOrbitSpace.cotoralPartialOrder`,
  `TopologicalGroup.ChabautyOrbitSpace.IsCotoralClass.mapIncl`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise commutatorElement

section PontryaginAndCompactHelpers

private lemma subsingleton_of_preconnected_discrete {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [DiscreteTopology X] : Subsingleton X :=
  ⟨fun a b ↦ by
    have hcl : IsClopen ({a} : Set X) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    rcases isClopen_iff.mp hcl with h0 | h1
    · exact absurd (mem_singleton a) (h0 ▸ notMem_empty a)
    · exact ((h1 ▸ mem_univ b : b ∈ ({a} : Set X)) : b = a).symm⟩

private lemma circle_eq_one_of_forall_pow_re_pos (z : Circle)
    (hz : ∀ n : ℕ, 0 < ((z ^ n : Circle) : ℂ).re) : z = 1 := by
  by_contra hne
  have hz_exp : (z : ℂ) = Complex.exp (Complex.arg (z : ℂ) * Complex.I) := by
    simpa [Circle.norm_coe z] using (Complex.norm_mul_exp_arg_mul_I (z : ℂ)).symm
  have harg_pos : 0 < |Complex.arg (z : ℂ)| :=
    abs_pos.mpr fun h0 ↦ hne <| Circle.ext <| by rw [hz_exp, h0]; simp
  have hre1 : 0 < (z : ℂ).re := by simpa using hz 1
  have harg_lt : |Complex.arg (z : ℂ)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)
  let n : ℕ := Nat.floor (Real.pi / (2 * |Complex.arg (z : ℂ)|)) + 1
  have h1 : Real.pi / (2 * |Complex.arg (z : ℂ)|) < (n : ℝ) := by
    dsimp [n]
    exact_mod_cast Nat.lt_floor_add_one _
  have h2 : (n : ℝ) ≤ Real.pi / (2 * |Complex.arg (z : ℂ)|) + 1 := by
    dsimp [n]
    push_cast
    linarith [Nat.floor_le
      (div_nonneg Real.pi_nonneg (by positivity : 0 ≤ 2 * |Complex.arg (z : ℂ)|))]
  have hlow : Real.pi / 2 < (n : ℝ) * |Complex.arg (z : ℂ)| := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * |Complex.arg (z : ℂ)|)).mp h1
    linarith
  have hhigh : (n : ℝ) * |Complex.arg (z : ℂ)| < Real.pi := by
    have hmul : ((n : ℝ) - 1) * |Complex.arg (z : ℂ)| ≤ Real.pi / 2 := by
      have hdiv : Real.pi / (2 * |Complex.arg (z : ℂ)|) * |Complex.arg (z : ℂ)| = Real.pi / 2 := by
        field_simp [harg_pos.ne']
      nlinarith [harg_pos.le]
    linarith
  have hcos_neg : Real.cos ((n : ℝ) * Complex.arg (z : ℂ)) < 0 := by
    rw [← Real.cos_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hlow (by linarith [Real.pi_pos])
  have hpow_re : ((z ^ n : Circle) : ℂ).re = Real.cos ((n : ℝ) * Complex.arg (z : ℂ)) := by
    calc ((z ^ n : Circle) : ℂ).re
        = ((z : ℂ) ^ n).re := by rw [Circle.coe_pow]
      _ = (Complex.exp (Complex.arg (z : ℂ) * Complex.I) ^ n).re := by
            conv_lhs => rw [hz_exp]
      _ = (Complex.exp (((n : ℝ) * Complex.arg (z : ℂ) : ℝ) * Complex.I)).re := by
            rw [← Complex.exp_nat_mul]
            congr 2
            push_cast
            ring
      _ = Real.cos ((n : ℝ) * Complex.arg (z : ℂ)) := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            ring
  linarith [hz n]

private lemma apply_eq_one_of_connected_compact_hom_family_aux
    {T B C : Type*} [TopologicalSpace T] [ConnectedSpace T]
    [Group B] [TopologicalSpace B] [CompactSpace B]
    [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C]
    (f : T → B →* C) (hf_cont : Continuous (fun p : T × B ↦ f p.1 p.2))
    {t₀ : T} (ht₀ : f t₀ = 1) (t : T) (b : B) : f t b = 1 := by
  suffices h : ∀ (χ : PontryaginDual C) (u : T) (x : B), χ (f u x) = 1 by
    by_contra hne
    obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one hne
    exact hχ (h χ t b)
  intro χ
  let U : Set Circle := {z : Circle | 0 < (z : ℂ).re}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have h1U : (1 : Circle) ∈ U := by simp [U]
  have hopen_fiber : ∀ (φ : B → Circle), IsOpen {u : T | ∀ x : B, χ (f u x) = φ x} := by
    intro φ
    rw [isOpen_iff_mem_nhds]
    intro u₁ hu₁
    let F : T × B → Circle := fun p ↦ χ (f p.1 p.2) * (χ (f u₁ p.2))⁻¹
    have hF_cont : Continuous F :=
      ((map_continuous χ).comp hf_cont).mul
        (((map_continuous χ).comp (hf_cont.comp (continuous_const.prodMk continuous_snd))).inv)
    have hsub : ({u₁} : Set T) ×ˢ Set.univ ⊆ F ⁻¹' U := by
      rintro ⟨u, x⟩ ⟨hu, _⟩
      obtain rfl : u = u₁ := hu
      simpa [F] using h1U
    obtain ⟨V, _, hV_open, _, hu₁V, hW_univ, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ (hU_open.preimage hF_cont) hsub
    refine Filter.mem_of_superset (hV_open.mem_nhds (hu₁V rfl)) fun u hu x ↦ ?_
    have hz_eq : χ (f u x) * (χ (f u₁ x))⁻¹ = 1 := by
      refine circle_eq_one_of_forall_pow_re_pos _ fun n ↦ ?_
      have hmem : F (u, x ^ n) ∈ U := hVW ⟨hu, hW_univ (mem_univ _)⟩
      have hpow : F (u, x ^ n) = (χ (f u x) * (χ (f u₁ x))⁻¹) ^ n := by
        simp only [F, map_pow, inv_pow, mul_pow]
      exact hpow ▸ hmem
    exact (eq_of_mul_inv_eq_one hz_eq).trans (hu₁ x)
  let S : Set T := {u : T | ∀ x : B, χ (f u x) = 1}
  have hS_open : IsOpen S := by simpa [S, ht₀] using hopen_fiber (fun _ ↦ 1)
  have hS_compl_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro u₁ hu₁
    refine ⟨{u : T | ∀ x : B, χ (f u x) = χ (f u₁ x)}, fun u hu hcon ↦ ?_,
      hopen_fiber (fun x ↦ χ (f u₁ x)), fun _ ↦ rfl⟩
    exact hu₁ fun x ↦ (hu x).symm.trans (hcon x)
  have hS_closed : IsClosed S := by simpa using hS_compl_open.isClosed_compl
  have hS_univ : S = Set.univ := by
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h0 | h1
    · have ht : t₀ ∈ S := fun x ↦ by simp [ht₀]
      rw [h0] at ht
      exact False.elim (notMem_empty t₀ ht)
    · exact h1
  intro u x
  have hu : u ∈ S := hS_univ ▸ mem_univ u
  exact hu x

private lemma apply_eq_one_of_connected_compact_hom_family
    {T B C : Type*} [TopologicalSpace T] [ConnectedSpace T]
    [Group B] [TopologicalSpace B] [CompactSpace B]
    [Group C] [IsMulCommutative C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [T2Space C]
    (f : T → B →* C) (hf_cont : Continuous (fun p : T × B ↦ f p.1 p.2))
    {t₀ : T} (ht₀ : f t₀ = 1) (t : T) (b : B) : f t b = 1 :=
  @apply_eq_one_of_connected_compact_hom_family_aux T B C _ _ _ _ _
    { ‹Group C› with mul_comm := mul_comm' } _ _ _ _ f hf_cont t₀ ht₀ t b

private lemma isClosed_mul_right_of_isCompact_no_t2 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {F K : Set G} (hF : IsClosed F) (hK : IsCompact K) :
    IsClosed (F * K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hsub : ({x} : Set G) ×ˢ K ⊆ (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' Fᶜ := by
    rintro ⟨y, k⟩ ⟨hy, hk⟩ hmem
    rw [mem_singleton_iff] at hy
    subst hy
    exact hx ⟨y * k⁻¹, hmem, k, hk, by group⟩
  obtain ⟨U, _, hU_open, _, hxU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK
      (hF.isOpen_compl.preimage (continuous_fst.mul continuous_snd.inv)) hsub
  refine Filter.mem_of_superset (hU_open.mem_nhds (hxU rfl)) ?_
  rintro y hyU ⟨a, haF, k, hkK, rfl⟩
  exact hUV (mk_mem_prod hyU (hKV hkK)) (by simpa [mul_assoc] using haF)

private lemma compactSpace_of_subgroup_compact {Q : Type*} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] (N : Subgroup Q) [CompactSpace N] [CompactSpace (Q ⧸ N)] :
    CompactSpace Q := by
  have hN_comp : IsCompact (N : Set Q) := isCompact_iff_compactSpace.mpr ‹_›
  have hproper : IsProperMap (QuotientGroup.mk : Q → Q ⧸ N) := by
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hN_comp, fun q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have heq : (QuotientGroup.mk : Q → Q ⧸ N) ⁻¹' {QuotientGroup.mk g} =
        (fun n : N ↦ g * (n : Q)) '' Set.univ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, QuotientGroup.eq, mem_image, mem_univ, true_and]
      refine ⟨fun h ↦ ⟨⟨g⁻¹ * x, by simpa [mul_inv_rev] using N.inv_mem h⟩, by simp⟩, ?_⟩
      rintro ⟨n, rfl⟩
      simp [N.inv_mem n.2]
    rw [heq]
    exact isCompact_univ.image (continuous_const.mul continuous_subtype_val)
  exact ⟨by simpa using hproper.isCompact_preimage (isCompact_univ (X := Q ⧸ N))⟩

end PontryaginAndCompactHelpers

namespace Subgroup

section IsCotoralDef

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A subgroup `K` is **cotoral** in `H` (`K.IsCotoral H`) if `K ≤ H`, `K` is closed and normal
in `H`, and the quotient topological group `H ⧸ K.subgroupOf H` is compact, connected, and
commutative (a torus). -/
structure IsCotoral (K H : Subgroup G) : Prop where
  le : K ≤ H
  normal : (K.subgroupOf H).Normal
  isClosed : IsClosed (K.subgroupOf H : Set H)
  compact : CompactSpace (H ⧸ K.subgroupOf H)
  connected : ConnectedSpace (H ⧸ K.subgroupOf H)
  commutative : let _ := normal; IsMulCommutative (H ⧸ K.subgroupOf H)

/-- Definitional unfolding of `Subgroup.IsCotoral`. -/
theorem isCotoral_def (K H : Subgroup G) :
    K.IsCotoral H =
      (K ≤ H ∧ IsClosed (K.subgroupOf H : Set H) ∧ CompactSpace (H ⧸ K.subgroupOf H) ∧
        ConnectedSpace (H ⧸ K.subgroupOf H) ∧
        ∃ (_ : (K.subgroupOf H).Normal), IsMulCommutative (H ⧸ K.subgroupOf H)) := by
  exact propext ⟨fun h ↦ ⟨h.le, h.isClosed, h.compact, h.connected, h.normal, h.commutative⟩,
    fun ⟨hle, hcl, hcomp, hconn, hnorm, hcomm⟩ ↦ ⟨hle, hnorm, hcl, hcomp, hconn, hcomm⟩⟩

/-- Every subgroup is cotoral in itself. -/
theorem IsCotoral.refl (H : Subgroup G) : H.IsCotoral H := by
  have hnorm : (H.subgroupOf H).Normal := by rw [subgroupOf_self]; infer_instance
  have hsub : Subsingleton (H ⧸ H.subgroupOf H) :=
    ⟨Quotient.ind₂ fun _ _ ↦ Quotient.sound
      (QuotientGroup.leftRel_apply.mpr (by simp))⟩
  exact ⟨le_rfl, hnorm, by simp [subgroupOf_self], Finite.compactSpace, inferInstance,
    ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩⟩

/-- Antisymmetry of `Subgroup.IsCotoral`. -/
theorem IsCotoral.antisymm {K H : Subgroup G} (hKH : K.IsCotoral H) (hHK : H.IsCotoral K) :
    K = H :=
  le_antisymm hKH.le hHK.le

/-- `Subgroup.IsCotoral` is preserved by any topological group isomorphism `e : G ≃ₜ* G'`. -/
theorem IsCotoral.map_continuousMulEquiv {G' : Type*} [Group G'] [TopologicalSpace G']
    {K H : Subgroup G} (hKH : K.IsCotoral H) (e : G ≃ₜ* G') :
    (K.map e.toMonoidHom).IsCotoral (H.map e.toMonoidHom) := by
  let eH : H ≃ₜ* H.map e.toMonoidHom :=
    { toMulEquiv :=
        { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            obtain ⟨x, hx, hxEq⟩ := y.2
            have hEq : x = e.symm y.1 := (e.symm_apply_apply x).symm.trans (congrArg e.symm hxEq)
            exact hEq ▸ hx⟩
          left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
          right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _) }
      continuous_toFun := by
        have h1 : Continuous (fun x : H ↦ e x.1) := e.continuous.comp continuous_subtype_val
        exact h1.subtype_mk _
      continuous_invFun := by
        have h1 : Continuous (fun y : H.map e.toMonoidHom ↦ e.symm y.1) :=
          e.symm.continuous.comp continuous_subtype_val
        exact h1.subtype_mk _ }
  have hle : K.map e.toMonoidHom ≤ H.map e.toMonoidHom := Subgroup.map_mono hKH.le
  have hmap_sub : (K.subgroupOf H).map eH.toMulEquiv.toMonoidHom =
      (K.map e.toMonoidHom).subgroupOf (H.map e.toMonoidHom) := by
    ext ⟨y, hy⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨⟨x, hxH⟩, hxK, hyEq⟩
      exact ⟨x, hxK, congrArg Subtype.val hyEq⟩
    · rintro ⟨x, hxK, hxEq⟩
      exact ⟨⟨x, hKH.le hxK⟩, hxK, Subtype.ext hxEq⟩
  have hnorm_H : (K.subgroupOf H).Normal := hKH.normal
  have hnorm_map : ((K.map e.toMonoidHom).subgroupOf (H.map e.toMonoidHom)).Normal := by
    rw [← hmap_sub]
    exact Subgroup.Normal.map hnorm_H eH.toMulEquiv.toMonoidHom eH.surjective
  let qEquiv : H ⧸ K.subgroupOf H ≃ₜ*
      (H.map e.toMonoidHom) ⧸ (K.map e.toMonoidHom).subgroupOf (H.map e.toMonoidHom) :=
    eH.quotientCongr (K.subgroupOf H) ((K.map e.toMonoidHom).subgroupOf (H.map e.toMonoidHom))
      hmap_sub
  have hclosed_sub : IsClosed ((K.subgroupOf H).map eH.toMulEquiv.toMonoidHom :
      Set (H.map e.toMonoidHom)) := by
    change IsClosed (eH '' (K.subgroupOf H : Set H))
    exact eH.toHomeomorph.isClosed_image.mpr hKH.isClosed
  have hcomp_H : CompactSpace (H ⧸ K.subgroupOf H) := hKH.compact
  have hconn_H : ConnectedSpace (H ⧸ K.subgroupOf H) := hKH.connected
  have hcomm_H : IsMulCommutative (H ⧸ K.subgroupOf H) := hKH.commutative
  refine ⟨hle, hnorm_map, ?_, qEquiv.toHomeomorph.compactSpace, ?_, ?_⟩
  · rw [← hmap_sub]
    exact hclosed_sub
  · exact connectedSpace_iff_univ.mpr
      (qEquiv.surjective.range_eq ▸ isConnected_range qEquiv.continuous)
  · exact ⟨⟨fun a b ↦ by
      obtain ⟨a₀, rfl⟩ := qEquiv.surjective a
      obtain ⟨b₀, rfl⟩ := qEquiv.surjective b
      rw [← map_mul qEquiv, ← map_mul qEquiv, mul_comm' a₀ b₀]⟩⟩

/-- Conjugation in a topological group preserves `Subgroup.IsCotoral`. -/
theorem IsCotoral.map_conj [IsTopologicalGroup G] {K H : Subgroup G} (hKH : K.IsCotoral H)
    (g : G) : (MulAut.conj g • K).IsCotoral (MulAut.conj g • H) := by
  let c : G ≃ₜ* G :=
    { toMulEquiv := MulAut.conj g
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := (IsTopologicalGroup.continuous_conj g⁻¹).congr fun x ↦ by simp }
  have h := hKH.map_continuousMulEquiv c
  have hK : K.map c.toMonoidHom = MulAut.conj g • K := by
    refine SetLike.ext fun x ↦ ?_
    rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    exact ⟨fun ⟨y, hy, hEq⟩ ↦ by rw [← hEq]; simpa [c, mul_assoc] using hy,
      fun hx ↦ ⟨g⁻¹ * x * g, hx, by simp [c, mul_assoc]⟩⟩
  have hH : H.map c.toMonoidHom = MulAut.conj g • H := by
    refine SetLike.ext fun x ↦ ?_
    rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    exact ⟨fun ⟨y, hy, hEq⟩ ↦ by rw [← hEq]; simpa [c, mul_assoc] using hy,
      fun hx ↦ ⟨g⁻¹ * x * g, hx, by simp [c, mul_assoc]⟩⟩
  rwa [← hK, ← hH]

/-- In a finite `T1` subgroup `H`, `K.IsCotoral H` holds iff `K = H`. -/
theorem isCotoral_iff_eq_of_finite [T1Space G] {K H : Subgroup G} [Finite H] :
    K.IsCotoral H ↔ K = H := by
  refine ⟨fun hKH ↦ ?_, fun hEq ↦ hEq ▸ IsCotoral.refl H⟩
  have := hKH.normal
  have := hKH.connected
  have : Finite (H ⧸ K.subgroupOf H) := Quotient.finite _
  have : DiscreteTopology (H ⧸ K.subgroupOf H) := Finite.instDiscreteTopology
  have : Subsingleton (H ⧸ K.subgroupOf H) := subsingleton_of_preconnected_discrete
  refine le_antisymm hKH.le fun x hxH ↦ ?_
  have heq : (QuotientGroup.mk ⟨x, hxH⟩ : H ⧸ K.subgroupOf H) = 1 := Subsingleton.elim _ _
  exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp heq)

end IsCotoralDef

section IsCotoralClosedHelper

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma isClosed_subgroupOf_trans {K L H : Subgroup G}
    (hKL_le : K ≤ L) (hLH_le : L ≤ H)
    (hKL_closed : IsClosed (K.subgroupOf L : Set L))
    (hLH_closed : IsClosed (L.subgroupOf H : Set H)) :
    IsClosed (K.subgroupOf H : Set H) := by
  let ι : L → H := Subgroup.inclusion hLH_le
  have hι_ind : IsInducing ι :=
    Topology.IsEmbedding.subtypeVal.isInducing.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val
  have hι_inj : Injective ι := Subgroup.inclusion_injective hLH_le
  have hι_range : Set.range ι = (L.subgroupOf H : Set H) := by
    ext ⟨h, hhH⟩
    simp [ι, Subgroup.inclusion, Subgroup.mem_subgroupOf]
  have hι_closedEmb : IsClosedEmbedding ι :=
    ⟨⟨hι_ind, hι_inj⟩, hι_range ▸ hLH_closed⟩
  have himg : ι '' (K.subgroupOf L : Set L) = (K.subgroupOf H : Set H) := by
    ext ⟨h, hhH⟩
    simp only [mem_image, SetLike.mem_coe, Subgroup.mem_subgroupOf, ι, Subgroup.inclusion]
    refine ⟨fun ⟨⟨l, hlL⟩, hlK, hEq⟩ ↦ ?_, fun hhK ↦ ⟨⟨h, hKL_le hhK⟩, hhK, rfl⟩⟩
    have hlh : l = h := congrArg Subtype.val hEq
    exact hlh ▸ hlK
  rw [← himg]
  exact hι_closedEmb.isClosedMap _ hKL_closed

end IsCotoralClosedHelper

section IsCotoralTrans

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- General transitivity of `Subgroup.IsCotoral` assuming normality and commutativity of the
outer quotient `H ⧸ K.subgroupOf H`. -/
theorem IsCotoral.trans_of_normal_of_isMulCommutative {K L H : Subgroup G}
    (hKL : K.IsCotoral L) (hLH : L.IsCotoral H)
    (hKH_norm : (K.subgroupOf H).Normal)
    (hKH_comm : IsMulCommutative (H ⧸ K.subgroupOf H)) :
    K.IsCotoral H := by
  have := hKH_norm
  have := hKL.normal
  have := hLH.normal
  have hKH_le : K ≤ H := hKL.le.trans hLH.le
  have hKH_closed : IsClosed (K.subgroupOf H : Set H) :=
    isClosed_subgroupOf_trans hKL.le hLH.le hKL.isClosed hLH.isClosed
  let Q := H ⧸ K.subgroupOf H
  let Z : Subgroup Q := (L.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H))
  have hZ_norm : Z.Normal :=
    Subgroup.Normal.map hLH.normal (QuotientGroup.mk' (K.subgroupOf H))
      (QuotientGroup.mk'_surjective _)
  let φL : L →* Q := (QuotientGroup.mk' (K.subgroupOf H)).comp (Subgroup.inclusion hLH.le)
  have hφL_cont : Continuous φL :=
    QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)
  have hφL_ker : K.subgroupOf L ≤ φL.ker := fun l hl ↦ by
    change QuotientGroup.mk (⟨(l : G), hLH.le l.2⟩ : H) = 1
    exact (QuotientGroup.eq_one_iff _).mpr hl
  let ψL : L ⧸ K.subgroupOf L →* Z :=
    (QuotientGroup.lift (K.subgroupOf L) φL hφL_ker).codRestrict Z fun q ↦ by
      obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨⟨l.1, hLH.le l.2⟩, l.2, rfl⟩
  have hψL_cont : Continuous ψL :=
    (Continuous.quotient_lift hφL_cont _).subtype_mk _
  have hψL_surj : Function.Surjective ψL := by
    rintro ⟨q, ⟨h, hhL, rfl⟩⟩
    exact ⟨QuotientGroup.mk ⟨h, hhL⟩, Subtype.ext rfl⟩
  have hZ_conn : ConnectedSpace Z := by
    have := hKL.connected
    exact connectedSpace_iff_univ.mpr (hψL_surj.range_eq ▸ isConnected_range hψL_cont)
  have hZ_comp : CompactSpace Z := by
    have := hKL.compact
    exact hψL_surj.compactSpace hψL_cont
  let ψQ : H ⧸ L.subgroupOf H →* Q ⧸ Z :=
    QuotientGroup.lift (L.subgroupOf H)
      ((QuotientGroup.mk' Z).comp (QuotientGroup.mk' (K.subgroupOf H))) fun h hhL ↦ by
        change QuotientGroup.mk (QuotientGroup.mk h : Q) = 1
        exact (QuotientGroup.eq_one_iff _).mpr ⟨h, hhL, rfl⟩
  have hψQ_cont : Continuous ψQ :=
    Continuous.quotient_lift (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk) _
  have hψQ_surj : Function.Surjective ψQ := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨QuotientGroup.mk h, rfl⟩
  have hQZ_conn : ConnectedSpace (Q ⧸ Z) := by
    have := hLH.connected
    exact connectedSpace_iff_univ.mpr (hψQ_surj.range_eq ▸ isConnected_range hψQ_cont)
  have hQZ_comp : CompactSpace (Q ⧸ Z) := by
    have := hLH.compact
    exact hψQ_surj.compactSpace hψQ_cont
  have hQ_comp : CompactSpace Q := compactSpace_of_subgroup_compact Z
  have hQ_conn : ConnectedSpace Q :=
    @Subgroup.connectedSpace_of_quotient Q _ _ _ Z hZ_conn.toPreconnectedSpace
      hQZ_conn.toPreconnectedSpace
  exact ⟨hKH_le, hKH_norm, hKH_closed, hQ_comp, hQ_conn, hKH_comm⟩

/-- In a commutative subgroup `H`, `Subgroup.IsCotoral` is unconditionally transitive. -/
theorem IsCotoral.trans_of_isMulCommutative {K L H : Subgroup G}
    [IsMulCommutative H] (hKL : K.IsCotoral L) (hLH : L.IsCotoral H) : K.IsCotoral H := by
  have hnorm : (K.subgroupOf H).Normal := ⟨fun k hk h ↦ by
    rw [Subgroup.mem_subgroupOf] at hk ⊢
    change (h * k * h⁻¹ : H) ∈ K.subgroupOf H
    have heq : h * k * h⁻¹ = k := by rw [mul_comm' h k, mul_assoc, mul_inv_cancel, mul_one]
    simpa [Subgroup.mem_subgroupOf, heq] using hk⟩
  have := hnorm
  have hcomm : IsMulCommutative (H ⧸ K.subgroupOf H) := ⟨⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm' x y]⟩⟩
  exact hKL.trans_of_normal_of_isMulCommutative hLH hnorm hcomm

end IsCotoralTrans

private def conjSubgroupMulEquiv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L H : Subgroup G} (hLH : L.IsCotoral H) (h : H) : L ≃ₜ* L :=
  { toFun := fun l ↦ ⟨h.1 * l.1 * h.1⁻¹, by
      have hmem := hLH.normal.conj_mem ⟨l.1, hLH.le l.2⟩ l.2 h
      simpa [Subgroup.mem_subgroupOf] using hmem⟩
    invFun := fun l ↦ ⟨h.1⁻¹ * l.1 * h.1, by
      have hmem := hLH.normal.conj_mem ⟨l.1, hLH.le l.2⟩ l.2 h⁻¹
      simpa [Subgroup.mem_subgroupOf] using hmem⟩
    left_inv := fun l ↦ Subtype.ext (by simp [mul_assoc])
    right_inv := fun l ↦ Subtype.ext (by simp [mul_assoc])
    map_mul' := fun l₁ l₂ ↦ Subtype.ext (by simp [Subgroup.coe_mul, mul_assoc])
    continuous_toFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    continuous_invFun :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _ }

@[simp] private lemma conjSubgroupMulEquiv_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L H : Subgroup G} (hLH : L.IsCotoral H) :
    conjSubgroupMulEquiv hLH 1 = ContinuousMulEquiv.refl L := by
  ext l
  simp [conjSubgroupMulEquiv]

section IsCotoralTransCompact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For any compact subgroup `H` of a topological group `G`, `Subgroup.IsCotoral` is
unconditionally transitive (via Pontryagin character separation on `L / \overline{[L, L]}` and on
the central torus `L / K` inside `H / K`). -/
theorem IsCotoral.trans_of_compactSpace {K L H : Subgroup G}
    [CompactSpace H] (hKL : K.IsCotoral L) (hLH : L.IsCotoral H) : K.IsCotoral H := by
  have := hKL.normal
  have := hLH.normal
  have hKH_le : K ≤ H := hKL.le.trans hLH.le
  let eLH : L.subgroupOf H ≃ₜ* L := Subgroup.subgroupOfContinuousMulEquivOfLe hLH.le
  have : CompactSpace (L.subgroupOf H) := isCompact_iff_compactSpace.mp hLH.isClosed.isCompact
  have : CompactSpace L := eLH.toHomeomorph.compactSpace
  let M : Subgroup L := (_root_.commutator L).topologicalClosure
  have hM_norm_L : M.Normal := Subgroup.is_normal_topologicalClosure _
  have hM_closed_L : IsClosed (M : Set L) := Subgroup.isClosed_topologicalClosure _
  have hM_le_K : M ≤ K.subgroupOf L := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hKL.isClosed
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have := hKL.commutative
    change ⁅a, b⁆ ∈ K.subgroupOf L
    rw [← QuotientGroup.eq_one_iff (N := K.subgroupOf L), commutatorElement_def]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_comm' (QuotientGroup.mk a : L ⧸ K.subgroupOf L) (QuotientGroup.mk b)]
    group
  let A := L ⧸ M
  have hA_t1 : T1Space A := QuotientGroup.t1Space_iff.mpr hM_closed_L
  have hA_t2 : T2Space A := inferInstance
  have hA_comp : CompactSpace A := Quotient.compactSpace
  have hA_comm : IsMulCommutative A := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := M) a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := M) b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hcomm : ⁅x⁻¹, y⁻¹⁆ ∈ M := Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top y⁻¹))
    rw [commutatorElement_def] at hcomm
    simpa [mul_assoc, mul_inv_rev] using M.inv_mem hcomm
  let conjL (h : H) : L ≃ₜ* L := conjSubgroupMulEquiv hLH h
  have hconjL_M : ∀ h : H, M.map (conjL h).toMonoidHom = M := fun h ↦ by
    have hcomm : (_root_.commutator L).map (conjL h).toMonoidHom = _root_.commutator L :=
      map_commutator_of_surjective (conjL h).surjective
    have hcl : M.map (conjL h).toMonoidHom =
        ((_root_.commutator L).map (conjL h).toMonoidHom).topologicalClosure := by
      apply SetLike.coe_injective
      rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
        Subgroup.coe_map]
      exact (conjL h).toHomeomorph.image_closure _
    rw [hcl, hcomm]
  let conjA (h : H) : A →* A :=
    QuotientGroup.map M M (conjL h).toMonoidHom fun l hl ↦ by
      rw [← hconjL_M h]
      exact Subgroup.mem_map_of_mem _ hl
  have hconjA_triv : ∀ l : L, conjA ⟨l.1, hLH.le l.2⟩ = MonoidHom.id A := fun l ↦ by
    apply MonoidHom.ext
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := M) a
    change QuotientGroup.mk (conjL ⟨l.1, hLH.le l.2⟩ x) = QuotientGroup.mk x
    have hconj_eq : conjL ⟨l.1, hLH.le l.2⟩ x = l * x * l⁻¹ := Subtype.ext rfl
    rw [hconj_eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_comm' (QuotientGroup.mk l : A) (QuotientGroup.mk x), mul_assoc, mul_inv_cancel, mul_one]
  have hconj_mul : ∀ a b : H, conjA (a * b) = (conjA a).comp (conjA b) := fun a b ↦ by
    apply MonoidHom.ext
    intro x
    obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective (s := M) x
    change QuotientGroup.mk (conjL (a * b) l) = QuotientGroup.mk (conjL a (conjL b l))
    apply congr_arg QuotientGroup.mk
    apply Subtype.ext
    change (a * b : H).1 * l.1 * (a * b : H).1⁻¹ =
      a.1 * (b.1 * l.1 * b.1⁻¹) * a.1⁻¹
    rw [Subgroup.coe_mul, mul_inv_rev]
    group
  have hconj_inv : ∀ a : H, (conjA a).comp (conjA a⁻¹) = MonoidHom.id A := fun a ↦ by
    apply MonoidHom.ext
    intro x
    obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective (s := M) x
    change QuotientGroup.mk (conjL a (conjL a⁻¹ l)) = QuotientGroup.mk l
    apply congr_arg QuotientGroup.mk
    apply Subtype.ext
    change a.1 * ((a⁻¹ : H).1 * l.1 * (a⁻¹ : H).1⁻¹) * a.1⁻¹ = l.1
    rw [Subgroup.coe_inv]
    group
  let act (q : H ⧸ L.subgroupOf H) : A →* A :=
    Quotient.liftOn' q conjA fun h₁ h₂ hab ↦ by
      have hmem : h₁⁻¹ * h₂ ∈ L.subgroupOf H := (QuotientGroup.leftRel_apply).mp hab
      have heq_l := hconjA_triv ⟨(h₁⁻¹ * h₂).1, hmem⟩
      have hstep : (conjA h₁⁻¹).comp (conjA h₂) = MonoidHom.id A := by
        have hsub : (⟨(⟨(h₁⁻¹ * h₂).1, hmem⟩ : L).1, hLH.le hmem⟩ : H) = h₁⁻¹ * h₂ :=
          Subtype.ext rfl
        rw [← hconj_mul, ← hsub]
        exact heq_l
      calc conjA h₁ = (conjA h₁).comp (MonoidHom.id A) := (MonoidHom.comp_id _).symm
        _ = (conjA h₁).comp ((conjA h₁⁻¹).comp (conjA h₂)) := by rw [hstep]
        _ = ((conjA h₁).comp (conjA h₁⁻¹)).comp (conjA h₂) := (MonoidHom.comp_assoc _ _ _).symm
        _ = conjA h₂ := by rw [hconj_inv, MonoidHom.id_comp]
  have hact_cont : Continuous (fun p : (H ⧸ L.subgroupOf H) × A ↦ act p.1 p.2) := by
    have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : H → H ⧸ L.subgroupOf H)
        (QuotientGroup.mk : L → A)) :=
      (QuotientGroup.isOpenQuotientMap_mk).prodMap (QuotientGroup.isOpenQuotientMap_mk)
    rw [← hq.continuous_comp_iff]
    refine QuotientGroup.continuous_mk.comp ?_
    change Continuous (fun p : H × L ↦ conjL p.1 p.2)
    exact (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).inv).subtype_mk _
  have hact_1 : act 1 = MonoidHom.id A := by
    apply MonoidHom.ext
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (s := M) a
    exact congr_arg QuotientGroup.mk (by simp [conjL])
  have := hLH.connected
  have hact_eq : ∀ (q : H ⧸ L.subgroupOf H) (a : A), act q a = a := by
    have hact_diff := apply_eq_one_of_connected_compact_hom_family
      (T := H ⧸ L.subgroupOf H) (B := A) (C := A)
      (fun q ↦
        { toFun := fun a ↦ act q a * a⁻¹
          map_one' := by simp
          map_mul' := fun a₁ a₂ ↦ by
            simp only [map_mul, mul_inv_rev]
            have hc2 : act q a₂ * a₁⁻¹ = a₁⁻¹ * act q a₂ := mul_comm' _ _
            calc act q a₁ * act q a₂ * (a₂⁻¹ * a₁⁻¹)
                = act q a₁ * act q a₂ * (a₁⁻¹ * a₂⁻¹) := by rw [mul_comm' a₂⁻¹ a₁⁻¹]
              _ = act q a₁ * (act q a₂ * a₁⁻¹) * a₂⁻¹ := by group
              _ = act q a₁ * (a₁⁻¹ * act q a₂) * a₂⁻¹ := by rw [hc2]
              _ = (act q a₁ * a₁⁻¹) * (act q a₂ * a₂⁻¹) := by group })
      (hact_cont.mul continuous_snd.inv)
      (MonoidHom.ext fun a ↦ by change act 1 a * a⁻¹ = 1; rw [hact_1]; simp)
    intro q a
    exact eq_of_mul_inv_eq_one (hact_diff q a)
  have hcomm_HL : ∀ (h : H) (l : L), h.1 * l.1 * h.1⁻¹ * l.1⁻¹ ∈ K := by
    intro h l
    have ha := hact_eq (QuotientGroup.mk h) (QuotientGroup.mk l)
    change QuotientGroup.mk (conjL h l) = QuotientGroup.mk l at ha
    have hmemM : l⁻¹ * conjL h l ∈ M := QuotientGroup.eq.mp ha.symm
    have hmemK : l⁻¹ * conjL h l ∈ K.subgroupOf L := hM_le_K hmemM
    have hconj := hKL.normal.conj_mem (l⁻¹ * conjL h l) hmemK (conjL h l)
    have hsimp : ((conjL h l) * (l⁻¹ * conjL h l) * (conjL h l)⁻¹).1 =
        h.1 * l.1 * h.1⁻¹ * l.1⁻¹ := by
      have hcl : (conjL h l).1 = h.1 * l.1 * h.1⁻¹ := rfl
      calc ((conjL h l) * (l⁻¹ * conjL h l) * (conjL h l)⁻¹).1
          = (conjL h l).1 * ((l.1)⁻¹ * (conjL h l).1) * ((conjL h l).1)⁻¹ := rfl
        _ = (conjL h l).1 * (l.1)⁻¹ * ((conjL h l).1 * ((conjL h l).1)⁻¹) := by group
        _ = (conjL h l).1 * (l.1)⁻¹ := by rw [mul_inv_cancel, mul_one]
        _ = h.1 * l.1 * h.1⁻¹ * l.1⁻¹ := by rw [hcl]
    exact hsimp ▸ hconj
  have hKH_norm : (K.subgroupOf H).Normal := ⟨fun k hk h ↦ by
    have hmem := hcomm_HL h ⟨k.1, hKL.le hk⟩
    have hprod : (h.1 * k.1 * h.1⁻¹ * k.1⁻¹) * k.1 = h.1 * k.1 * h.1⁻¹ := by group
    rw [Subgroup.mem_subgroupOf]
    change h.1 * k.1 * h.1⁻¹ ∈ K
    exact hprod ▸ K.mul_mem hmem hk⟩
  have hKH_closed : IsClosed (K.subgroupOf H : Set H) :=
    isClosed_subgroupOf_trans hKL.le hLH.le hKL.isClosed hLH.isClosed
  let Q := H ⧸ K.subgroupOf H
  let Z : Subgroup Q := (L.subgroupOf H).map (QuotientGroup.mk' (K.subgroupOf H))
  have hZ_norm : Z.Normal :=
    Subgroup.Normal.map hLH.normal (QuotientGroup.mk' (K.subgroupOf H))
      (QuotientGroup.mk'_surjective _)
  have hZ_pre : (QuotientGroup.mk : H → Q) ⁻¹' (Z : Set Q) = (L.subgroupOf H : Set H) := by
    ext h
    simp only [mem_preimage, SetLike.mem_coe, Z, Subgroup.mem_map, QuotientGroup.mk'_apply,
      QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine ⟨fun ⟨l, hlL, hlk⟩ ↦ ?_, fun hl ↦ ⟨h, hl, by simp⟩⟩
    have hh : l.1 * (l.1⁻¹ * h.1) = h.1 := by group
    exact hh ▸ L.mul_mem hlL (hKL.le hlk)
  have hZ_closed : IsClosed (Z : Set Q) :=
    (QuotientGroup.isQuotientMap_mk (K.subgroupOf H)).isClosed_preimage.mp
      (hZ_pre.symm ▸ hLH.isClosed)
  have hZ_central : Z ≤ Subgroup.center Q := by
    rintro z ⟨h₁, hh₁L, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    simpa [Subgroup.mem_subgroupOf, mul_assoc, mul_inv_rev] using
      K.inv_mem (hcomm_HL h⁻¹ ⟨h₁.1⁻¹, L.inv_mem hh₁L⟩)
  have hQ_t1 : T1Space Q := QuotientGroup.t1Space_iff.mpr hKH_closed
  have hQ_t2 : T2Space Q := inferInstance
  have hZ_t2 : T2Space Z := inferInstance
  have hZ_comp : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_closed.isCompact
  have hZ_comm : IsMulCommutative Z := ⟨⟨fun z₁ z₂ ↦ Subtype.ext
    (Subgroup.mem_center_iff.mp (hZ_central z₂.2) z₁.1)⟩⟩
  have hQZ_comp : CompactSpace (Q ⧸ Z) := Quotient.compactSpace
  let ψQ : H ⧸ L.subgroupOf H →* Q ⧸ Z :=
    QuotientGroup.lift (L.subgroupOf H)
      ((QuotientGroup.mk' Z).comp (QuotientGroup.mk' (K.subgroupOf H))) fun h hhL ↦ by
        change QuotientGroup.mk (QuotientGroup.mk h : Q) = 1
        exact (QuotientGroup.eq_one_iff _).mpr ⟨h, hhL, rfl⟩
  have hψQ_cont : Continuous ψQ :=
    Continuous.quotient_lift (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk) _
  have hψQ_surj : Function.Surjective ψQ := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨QuotientGroup.mk h, rfl⟩
  have hQZ_conn : ConnectedSpace (Q ⧸ Z) :=
    connectedSpace_iff_univ.mpr (hψQ_surj.range_eq ▸ isConnected_range hψQ_cont)
  have hQZ_comm : IsMulCommutative (Q ⧸ Z) := by
    have := hLH.commutative
    exact ⟨⟨fun a b ↦ by
      obtain ⟨a₀, rfl⟩ := hψQ_surj a
      obtain ⟨b₀, rfl⟩ := hψQ_surj b
      rw [← map_mul ψQ, ← map_mul ψQ, mul_comm' a₀ b₀]⟩⟩
  have hcomm_Q : ∀ x y : Q, x * y * x⁻¹ * y⁻¹ ∈ Z := fun x y ↦ by
    rw [← QuotientGroup.eq_one_iff (N := Z)]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_comm' (QuotientGroup.mk x : Q ⧸ Z) (QuotientGroup.mk y)]
    group
  let cBar_aux (x : Q) (y : Q) : Z := ⟨x * y * x⁻¹ * y⁻¹, hcomm_Q x y⟩
  have hcBar_inv : ∀ x₁ x₂ y₁ y₂ : Q,
      QuotientGroup.leftRel Z x₁ x₂ → QuotientGroup.leftRel Z y₁ y₂ →
        cBar_aux x₁ y₁ = cBar_aux x₂ y₂ := fun x₁ x₂ y₁ y₂ hx hy ↦ by
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ ∈ Z, x₂ = x₁ * z₁ :=
      ⟨x₁⁻¹ * x₂, QuotientGroup.leftRel_apply.mp hx, by group⟩
    obtain ⟨z₂, hz₂⟩ : ∃ z₂ ∈ Z, y₂ = y₁ * z₂ :=
      ⟨y₁⁻¹ * y₂, QuotientGroup.leftRel_apply.mp hy, by group⟩
    rcases hz₁ with ⟨hz₁Z, rfl⟩
    rcases hz₂ with ⟨hz₂Z, rfl⟩
    have hz1 := Subgroup.mem_center_iff.mp (hZ_central hz₁Z)
    have hz2i := Subgroup.mem_center_iff.mp (hZ_central (Z.inv_mem hz₂Z))
    have ha : (x₁ * z₁) * (y₁ * z₂) = x₁ * y₁ * z₁ * z₂ := by
      rw [mul_assoc, ← mul_assoc z₁, ← hz1 y₁]
      group
    have hb : (x₁ * z₁)⁻¹ * (y₁ * z₂)⁻¹ = z₂⁻¹ * z₁⁻¹ * x₁⁻¹ * y₁⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, ← mul_assoc (z₁⁻¹ * x₁⁻¹) z₂⁻¹, hz2i (z₁⁻¹ * x₁⁻¹)]
      group
    apply Subtype.ext
    change x₁ * y₁ * x₁⁻¹ * y₁⁻¹ = (x₁ * z₁) * (y₁ * z₂) * (x₁ * z₁)⁻¹ * (y₁ * z₂)⁻¹
    rw [mul_assoc ((x₁ * z₁) * (y₁ * z₂)), ha, hb]
    group
  let cBar (u : Q ⧸ Z) : (Q ⧸ Z) →* Z :=
    Quotient.liftOn' u (fun x ↦
      { toFun := fun v ↦ Quotient.liftOn' v (fun y ↦ cBar_aux x y)
          (fun y₁ y₂ hy ↦ hcBar_inv x x y₁ y₂ ((QuotientGroup.leftRel Z).refl _) hy)
        map_one' := Subtype.ext (by change x * 1 * x⁻¹ * 1⁻¹ = 1; group)
        map_mul' := fun v₁ v₂ ↦ by
          obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective (s := Z) v₁
          obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective (s := Z) v₂
          apply Subtype.ext
          have hc := Subgroup.mem_center_iff.mp (hZ_central (hcomm_Q x y₂)) y₁
          change x * (y₁ * y₂) * x⁻¹ * (y₁ * y₂)⁻¹ =
            (x * y₁ * x⁻¹ * y₁⁻¹) * (x * y₂ * x⁻¹ * y₂⁻¹)
          calc x * (y₁ * y₂) * x⁻¹ * (y₁ * y₂)⁻¹
              = x * y₁ * x⁻¹ * y₁⁻¹ * (y₁ * (x * y₂ * x⁻¹ * y₂⁻¹) * y₁⁻¹) := by group
            _ = (x * y₁ * x⁻¹ * y₁⁻¹) * (x * y₂ * x⁻¹ * y₂⁻¹) := by rw [hc]; group })
      (fun x₁ x₂ hx ↦ by
        apply MonoidHom.ext
        intro v
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := Z) v
        exact hcBar_inv x₁ x₂ y y hx ((QuotientGroup.leftRel Z).refl _))
  have hcBar_cont : Continuous (fun p : (Q ⧸ Z) × (Q ⧸ Z) ↦ cBar p.1 p.2) := by
    have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : Q → Q ⧸ Z)
        (QuotientGroup.mk : Q → Q ⧸ Z)) :=
      (QuotientGroup.isOpenQuotientMap_mk).prodMap (QuotientGroup.isOpenQuotientMap_mk)
    rw [← hq.continuous_comp_iff]
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun p : Q × Q ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
    exact ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
  have hcBar_1 : cBar 1 = 1 := by
    apply MonoidHom.ext
    intro v
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := Z) v
    exact Subtype.ext (by change (1 : Q) * y * (1 : Q)⁻¹ * y⁻¹ = 1; group)
  have hcBar_triv := apply_eq_one_of_connected_compact_hom_family cBar hcBar_cont hcBar_1
  have hQ_comm : IsMulCommutative Q := ⟨⟨fun x y ↦ by
    have h1 := congr_arg Subtype.val (hcBar_triv (QuotientGroup.mk x) (QuotientGroup.mk y))
    change x * y * x⁻¹ * y⁻¹ = 1 at h1
    exact mul_inv_eq_one.mp (by simpa [mul_assoc] using h1)⟩⟩
  exact hKL.trans_of_normal_of_isMulCommutative hLH hKH_norm hQ_comm

end IsCotoralTransCompact

end Subgroup

namespace TopologicalGroup

namespace ChabautySubgroups

section Cotoral

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A closed subgroup `K : ChabautySubgroups G` is **cotoral** in `H : ChabautySubgroups G` if
`K.toSubgroup.IsCotoral H.toSubgroup`. -/
def IsCotoral (K H : ChabautySubgroups G) : Prop :=
  K.toSubgroup.IsCotoral H.toSubgroup

/-- Definitional unfolding of `ChabautySubgroups.IsCotoral`. -/
theorem isCotoral_def (K H : ChabautySubgroups G) :
    K.IsCotoral H = K.toSubgroup.IsCotoral H.toSubgroup := rfl

/-- Characterization of `ChabautySubgroups.IsCotoral` (closedness of `K.subgroupOf H` holds
automatically because `K` is closed in `G`). -/
theorem isCotoral_iff {K H : ChabautySubgroups G} :
    K.IsCotoral H ↔
      K ≤ H ∧ CompactSpace (H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup) ∧
        ConnectedSpace (H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup) ∧
        ∃ (_ : (K.toSubgroup.subgroupOf H.toSubgroup).Normal),
          IsMulCommutative (H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup) := by
  rw [isCotoral_def, Subgroup.isCotoral_def, ChabautySubgroups.toSubgroup_le_iff]
  refine ⟨fun ⟨hle, _, hcomp, hconn, hnorm, hcomm⟩ ↦ ⟨hle, hcomp, hconn, hnorm, hcomm⟩,
    fun ⟨hle, hcomp, hconn, hnorm, hcomm⟩ ↦
      ⟨hle, K.isClosed.preimage continuous_subtype_val, hcomp, hconn, hnorm, hcomm⟩⟩

/-- Every closed subgroup is cotoral in itself. -/
theorem IsCotoral.refl (H : ChabautySubgroups G) : H.IsCotoral H :=
  Subgroup.IsCotoral.refl H.toSubgroup

/-- Antisymmetry of `ChabautySubgroups.IsCotoral`. -/
theorem IsCotoral.antisymm {K H : ChabautySubgroups G} (hKH : K.IsCotoral H) (hHK : H.IsCotoral K) :
    K = H :=
  toSubgroup_injective (Subgroup.IsCotoral.antisymm hKH hHK)

/-- Conjugation preserves `ChabautySubgroups.IsCotoral`. -/
theorem IsCotoral.smul [IsTopologicalGroup G] {K H : ChabautySubgroups G}
    (hKH : K.IsCotoral H) (g : G) : (g • K).IsCotoral (g • H) := by
  rw [isCotoral_def, toSubgroup_smul, toSubgroup_smul]
  exact hKH.map_conj g

@[simp] theorem isCotoral_smul_iff [IsTopologicalGroup G] (g : G) (K H : ChabautySubgroups G) :
    (g • K).IsCotoral (g • H) ↔ K.IsCotoral H :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- Transitivity of `ChabautySubgroups.IsCotoral` when `G` is a compact topological group. -/
theorem IsCotoral.trans [IsTopologicalGroup G] [CompactSpace G] {K L H : ChabautySubgroups G}
    (hKL : K.IsCotoral L) (hLH : L.IsCotoral H) : K.IsCotoral H := by
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  exact Subgroup.IsCotoral.trans_of_compactSpace hKL hLH

/-- Transitivity of `ChabautySubgroups.IsCotoral` when `G` is a commutative topological group. -/
theorem IsCotoral.trans_of_isMulCommutative [IsTopologicalGroup G] [IsMulCommutative G]
    {K L H : ChabautySubgroups G} (hKL : K.IsCotoral L) (hLH : L.IsCotoral H) : K.IsCotoral H :=
  Subgroup.IsCotoral.trans_of_isMulCommutative hKL hLH

/-- Pushforward inclusion along a closed subgroup `H : ClosedSubgroup G` preserves
`ChabautySubgroups.IsCotoral`. -/
theorem IsCotoral.mapIncl (H : ClosedSubgroup G) {K₁ K₂ : ChabautySubgroups H.toSubgroup}
    (h : K₁.IsCotoral K₂) :
    (ChabautySubgroups.mapIncl H K₁).IsCotoral (ChabautySubgroups.mapIncl H K₂) := by
  let L₁ : Subgroup G := K₁.toSubgroup.map H.toSubgroup.subtype
  let L₂ : Subgroup G := K₂.toSubgroup.map H.toSubgroup.subtype
  have hle : L₁ ≤ L₂ := Subgroup.map_mono h.le
  let e₂ : K₂.toSubgroup ≃ₜ* L₂ :=
    { toMulEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦
            have hyH : y.1 ∈ H.toSubgroup := by
              obtain ⟨x, _, hx⟩ := y.2
              exact hx ▸ x.2
            ⟨⟨y.1, hyH⟩, by
              obtain ⟨x, hx, hxEq⟩ := y.2
              have hEq : (⟨y.1, hyH⟩ : H.toSubgroup) = x := Subtype.ext hxEq.symm
              exact hEq ▸ hx⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl }
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have h1 : Continuous (fun y : L₂ ↦
            (⟨y.1, by obtain ⟨x, _, hx⟩ := y.2; exact hx ▸ x.2⟩ : H.toSubgroup)) :=
          continuous_subtype_val.subtype_mk _
        exact h1.subtype_mk _ }
  have hmap_sub : (K₁.toSubgroup.subgroupOf K₂.toSubgroup).map e₂.toMulEquiv.toMonoidHom =
      L₁.subgroupOf L₂ := by
    ext ⟨y, hy⟩
    change (∃ x ∈ K₁.toSubgroup.subgroupOf K₂.toSubgroup, e₂ x = ⟨y, hy⟩) ↔ y ∈ L₁
    constructor
    · rintro ⟨⟨x, hx₂⟩, hx₁, hyEq⟩
      exact ⟨x, hx₁, congrArg Subtype.val hyEq⟩
    · rintro ⟨x, hx₁, hxEq⟩
      exact ⟨⟨x, h.le hx₁⟩, hx₁, Subtype.ext hxEq⟩
  have hnorm₁ := h.normal
  have hnorm₂ : (L₁.subgroupOf L₂).Normal := by
    rw [← hmap_sub]
    exact Subgroup.Normal.map hnorm₁ e₂.toMulEquiv.toMonoidHom e₂.surjective
  let qEquiv : K₂.toSubgroup ⧸ K₁.toSubgroup.subgroupOf K₂.toSubgroup ≃ₜ*
      L₂ ⧸ L₁.subgroupOf L₂ :=
    e₂.quotientCongr (K₁.toSubgroup.subgroupOf K₂.toSubgroup) (L₁.subgroupOf L₂) hmap_sub
  have := h.compact
  have := h.connected
  have := h.commutative
  have hL₁_closed_G : IsClosed (L₁ : Set G) := (ChabautySubgroups.mapIncl H K₁).isClosed
  have hres : L₁.IsCotoral L₂ := by
    refine ⟨hle, hnorm₂, hL₁_closed_G.preimage continuous_subtype_val,
      qEquiv.toHomeomorph.compactSpace,
      connectedSpace_iff_univ.mpr
        (qEquiv.surjective.range_eq ▸ isConnected_range qEquiv.continuous),
      ?_⟩
    exact ⟨⟨fun a b ↦ by
      obtain ⟨a₀, rfl⟩ := qEquiv.surjective a
      obtain ⟨b₀, rfl⟩ := qEquiv.surjective b
      rw [← map_mul qEquiv, ← map_mul qEquiv, mul_comm' a₀ b₀]⟩⟩
  rw [ChabautySubgroups.isCotoral_def, ChabautySubgroups.mapIncl_def, ChabautySubgroups.mapIncl_def]
  exact hres

/-- For any compact topological group `G` and any closed subgroup `H : ChabautySubgroups G`, the
set `{K : ChabautySubgroups G | K.IsCotoral H}` of closed subgroups cotoral in `H` is closed in
`ChabautySubgroups G`. -/
theorem isClosed_setOf_isCotoral_right [IsTopologicalGroup G] [CompactSpace G]
    (H : ChabautySubgroups G) : IsClosed {K : ChabautySubgroups G | K.IsCotoral H} := by
  let S : Set (ChabautySubgroups G) := {K | K.IsCotoral H}
  rw [← closure_subset_iff_isClosed]
  intro K hK
  have hKH_le : K ≤ H := by
    have hcl : IsClosed {L : ChabautySubgroups G | L ≤ H} :=
      isClosed_le_chabautySubgroups.preimage (continuous_id.prodMk continuous_const)
    exact closure_minimal (fun L (hL : L ∈ S) ↦ hL.le) hcl hK
  have hKH_norm : (K.toSubgroup.subgroupOf H.toSubgroup).Normal := by
    refine ⟨fun k hk h ↦ ?_⟩
    by_contra hbad
    rw [Subgroup.mem_subgroupOf] at hbad
    obtain ⟨C, hC_comp, hInt, hC_sub⟩ :=
      exists_compact_subset K.isClosed.isOpen_compl hbad
    let V : Set G := (fun x : G ↦ h.1 * x * h.1⁻¹) ⁻¹' interior C
    have hV_open : IsOpen V :=
      isOpen_interior.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    let Ω : Set (ChabautySubgroups G) := toChabautyCloseds ⁻¹'
      (TopologicalSpace.ChabautyCloseds.chabautyMiss C ∩
        TopologicalSpace.ChabautyCloseds.chabautyHit V)
    have hΩ_open : IsOpen Ω :=
      ((TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss hC_comp).inter
        (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit hV_open)).preimage
          continuous_toChabautyCloseds
    have hKΩ : K ∈ Ω :=
      ⟨disjoint_compl_right.mono_right hC_sub, ⟨k.1, hk, hInt⟩⟩
    obtain ⟨L, hLΩ, hLS⟩ := mem_closure_iff.mp hK Ω hΩ_open hKΩ
    obtain ⟨hL_miss, x, hxL, hxV⟩ := hLΩ
    have hconj_L : h.1 * x * h.1⁻¹ ∈ L := by
      have hx_sub := hLS.normal.conj_mem ⟨x, hLS.le hxL⟩ hxL h
      simpa [Subgroup.mem_subgroupOf] using hx_sub
    exact Disjoint.notMem_of_mem_left hL_miss hconj_L (interior_subset hxV)
  have hKH_comm : IsMulCommutative (H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup) := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    by_contra hbad
    rw [Subgroup.mem_subgroupOf] at hbad
    let Ω : Set (ChabautySubgroups G) :=
      toChabautyCloseds ⁻¹'
        TopologicalSpace.ChabautyCloseds.chabautyMiss {(x.1 * y.1)⁻¹ * (y.1 * x.1)}
    have hΩ_open : IsOpen Ω :=
      (TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss isCompact_singleton).preimage
        continuous_toChabautyCloseds
    have hKΩ : K ∈ Ω := by simpa [Ω] using hbad
    obtain ⟨L, hL_miss, hLS⟩ := mem_closure_iff.mp hK Ω hΩ_open hKΩ
    have hL_comm : (x.1 * y.1)⁻¹ * (y.1 * x.1) ∈ L := by
      have := hLS.normal
      have := hLS.commutative
      have hmk : (QuotientGroup.mk x : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup) *
          QuotientGroup.mk y = QuotientGroup.mk y * QuotientGroup.mk x :=
        mul_comm' _ _
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hmk
      simpa [Subgroup.mem_subgroupOf] using hmk
    exact Disjoint.notMem_of_mem_left hL_miss hL_comm rfl
  have hKH_closed : IsClosed (K.toSubgroup.subgroupOf H.toSubgroup : Set H.toSubgroup) :=
    K.isClosed.preimage continuous_subtype_val
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  have hQ_comp : CompactSpace (H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup) :=
    Quotient.compactSpace
  have hQ_conn : ConnectedSpace (H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup) := by
    let Q := H.toSubgroup ⧸ K.toSubgroup.subgroupOf H.toSubgroup
    have hQ_t1 : T1Space Q := QuotientGroup.t1Space_iff.mpr hKH_closed
    have hQ_t2 : T2Space Q := inferInstance
    by_contra hnot
    have hnot_pre : ¬ PreconnectedSpace Q := fun hp ↦
      hnot { toPreconnectedSpace := hp, toNonempty := ⟨1⟩ }
    let Q₀ := Q ⧸ Subgroup.connectedComponentOfOne Q
    have hQ₀_t2 : T2Space Q₀ := TopologicalGroup.t2Space_quotient_connectedComponentOfOne Q
    have hQ₀_comp : CompactSpace Q₀ := Quotient.compactSpace
    have hQ₀_td : TotallyDisconnectedSpace Q₀ :=
      QuotientGroup.totallyDisconnectedSpace_connectedComponentOfOne
    have hQ₀_nontriv : Nontrivial Q₀ := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hpre : PreconnectedSpace Q := by
        rw [preconnectedSpace_iff_univ]
        have heq : (Set.univ : Set Q) = connectedComponent (1 : Q) := by
          ext q
          refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ q⟩
          have hq1 : (QuotientGroup.mk q : Q₀) = 1 := Subsingleton.elim _ _
          exact (QuotientGroup.eq_one_iff _).mp hq1
        rw [heq]
        exact isPreconnected_connectedComponent
      exact hnot_pre hpre
    obtain ⟨q₀, hq₀⟩ := exists_ne (1 : Q₀)
    obtain ⟨U₀, _, hU₀_sub⟩ :=
      TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
        (G := Q₀) (isClosed_singleton.isOpen_compl.mem_nhds hq₀.symm)
    let πQ : H.toSubgroup →* Q := QuotientGroup.mk' (K.toSubgroup.subgroupOf H.toSubgroup)
    let πQ₀ : Q →* Q₀ := QuotientGroup.mk' (Subgroup.connectedComponentOfOne Q)
    let M : OpenSubgroup H.toSubgroup :=
      U₀.comap (πQ₀.comp πQ) (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)
    have hM_ne_top : M.toSubgroup ≠ ⊤ := by
      intro htop
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q₀
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h
      have hxM : x ∈ M.toSubgroup := htop ▸ Subgroup.mem_top x
      exact hU₀_sub hxM rfl
    have hK_le_M : K.toSubgroup.subgroupOf H.toSubgroup ≤ M.toSubgroup := fun x hx ↦ by
      change πQ₀ (πQ x) ∈ U₀
      have hx1 : πQ x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      simp [hx1]
    let C : Set G := Subtype.val '' (M : Set H.toSubgroup)ᶜ
    have hC_comp : IsCompact C :=
      (M.isOpen.isClosed_compl.isCompact).image continuous_subtype_val
    have hKC : Disjoint (K : Set G) C := by
      rw [Set.disjoint_right]
      rintro _ ⟨x, hxM, rfl⟩ hxK
      exact hxM (hK_le_M hxK)
    let Ω : Set (ChabautySubgroups G) :=
      toChabautyCloseds ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyMiss C
    have hΩ_open : IsOpen Ω :=
      (TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss hC_comp).preimage
        continuous_toChabautyCloseds
    obtain ⟨L, hL_miss, hLS⟩ := mem_closure_iff.mp hK Ω hΩ_open hKC
    have hLM : L.toSubgroup.subgroupOf H.toSubgroup ≤ M.toSubgroup := fun x hxL ↦ by
      by_contra hxM
      exact Disjoint.notMem_of_mem_left hL_miss hxL ⟨x, hxM, rfl⟩
    let ψ : H.toSubgroup ⧸ L.toSubgroup.subgroupOf H.toSubgroup →
        H.toSubgroup ⧸ M.toSubgroup :=
      Quotient.lift
        (fun x : H.toSubgroup ↦ (QuotientGroup.mk x : H.toSubgroup ⧸ M.toSubgroup))
        fun _ _ h ↦ Quotient.sound (QuotientGroup.leftRel_apply.mpr
          (hLM (QuotientGroup.leftRel_apply.mp h)))
    have hψ_cont : Continuous ψ := Continuous.quotient_lift QuotientGroup.continuous_mk _
    have hψ_surj : Function.Surjective ψ := fun y ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨QuotientGroup.mk x, rfl⟩
    have := hLS.connected
    have _ : ConnectedSpace (H.toSubgroup ⧸ M.toSubgroup) :=
      connectedSpace_iff_univ.mpr (hψ_surj.range_eq ▸ isConnected_range hψ_cont)
    have _ : DiscreteTopology (H.toSubgroup ⧸ M.toSubgroup) :=
      QuotientGroup.discreteTopology M.isOpen
    have _ : Subsingleton (H.toSubgroup ⧸ M.toSubgroup) :=
      subsingleton_of_preconnected_discrete
    apply hM_ne_top
    rw [eq_top_iff]
    intro x _
    have hx1 : x⁻¹ * (1 : H.toSubgroup) ∈ M.toSubgroup :=
      QuotientGroup.leftRel_apply.mp (Quotient.exact
        (Subsingleton.elim (QuotientGroup.mk x) (QuotientGroup.mk (1 : H.toSubgroup))))
    simpa using inv_mem hx1
  exact ⟨hKH_le, hKH_norm, hKH_closed, hQ_comp, hQ_conn, hKH_comm⟩

end Cotoral

end ChabautySubgroups

namespace ChabautyOrbitSpace

section CotoralClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Cotoral order on `ChabautyOrbitSpace G`: `IsCotoralClass x y` holds if there exist
representatives `K` of `x` and `H` of `y` with `K.IsCotoral H`. -/
def IsCotoralClass (x y : ChabautyOrbitSpace G) : Prop :=
  ∃ K H : ChabautySubgroups G, mk K = x ∧ mk H = y ∧ K.IsCotoral H

/-- Definitional unfolding of `ChabautyOrbitSpace.IsCotoralClass`. -/
theorem isCotoralClass_def (x y : ChabautyOrbitSpace G) :
    IsCotoralClass x y =
      (∃ K H : ChabautySubgroups G, mk K = x ∧ mk H = y ∧ K.IsCotoral H) := rfl

/-- Characterization of `IsCotoralClass (mk K) (mk H)` by conjugating `K` into `H`. -/
theorem isCotoralClass_mk_iff {K H : ChabautySubgroups G} :
    IsCotoralClass (mk K) (mk H) ↔ ∃ g : G, (g • K).IsCotoral H := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨g • K, H, mk_smul g K, rfl, hg⟩⟩
  rintro ⟨K', H', hK', hH', hcot⟩
  obtain ⟨g₁, rfl⟩ := mk_eq_mk_iff_exists_smul.mp hK'.symm
  obtain ⟨g₂, rfl⟩ := mk_eq_mk_iff_exists_smul.mp hH'.symm
  refine ⟨g₂⁻¹ * g₁, ?_⟩
  have := hcot.smul g₂⁻¹
  simpa [mul_smul] using this

/-- Characterization of `IsCotoralClass (mk K) (mk H)` by conjugating `H`. -/
theorem isCotoralClass_mk_iff_right {K H : ChabautySubgroups G} :
    IsCotoralClass (mk K) (mk H) ↔ ∃ g : G, K.IsCotoral (g • H) := by
  rw [isCotoralClass_mk_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, ?_⟩⟩
  · simpa [← mul_smul] using hg.smul g⁻¹
  · simpa [← mul_smul] using hg.smul g⁻¹

/-- Any cotoral inclusion `K.IsCotoral H` induces `IsCotoralClass (mk K) (mk H)`. -/
theorem IsCotoralClass.of_isCotoral {K H : ChabautySubgroups G} (h : K.IsCotoral H) :
    IsCotoralClass (mk K) (mk H) :=
  ⟨K, H, rfl, rfl, h⟩

/-- Every cotoral class relation implies subconjugacy of representatives. -/
theorem IsCotoralClass.isSubconjugate {x y : ChabautyOrbitSpace G} (h : IsCotoralClass x y) :
    ∃ K H : ChabautySubgroups G, mk K = x ∧ mk H = y ∧
      Subgroup.IsSubconjugate K.toSubgroup H.toSubgroup := by
  obtain ⟨K, H, hKx, hHy, hcot⟩ := h
  exact ⟨K, H, hKx, hHy, ⟨1, by simpa using hcot.le⟩⟩

/-- Reflexivity of `ChabautyOrbitSpace.IsCotoralClass`. -/
theorem IsCotoralClass.refl (x : ChabautyOrbitSpace G) : IsCotoralClass x x := by
  induction x using ChabautyOrbitSpace.ind with | h H =>
  exact ⟨H, H, rfl, rfl, ChabautySubgroups.IsCotoral.refl H⟩

/-- Transitivity of `ChabautyOrbitSpace.IsCotoralClass` when `G` is compact. -/
theorem IsCotoralClass.trans [CompactSpace G] {x y z : ChabautyOrbitSpace G}
    (hxy : IsCotoralClass x y) (hyz : IsCotoralClass y z) : IsCotoralClass x z := by
  induction x using ChabautyOrbitSpace.ind with | h K =>
  induction y using ChabautyOrbitSpace.ind with | h L =>
  induction z using ChabautyOrbitSpace.ind with | h H =>
  obtain ⟨g₁, hg₁⟩ := isCotoralClass_mk_iff.mp hxy
  obtain ⟨g₂, hg₂⟩ := isCotoralClass_mk_iff.mp hyz
  refine isCotoralClass_mk_iff.mpr ⟨g₂ * g₁, ?_⟩
  rw [mul_smul]
  exact (hg₁.smul g₂).trans hg₂

/-- Transitivity of `ChabautyOrbitSpace.IsCotoralClass` when `G` is commutative. -/
theorem IsCotoralClass.trans_of_isMulCommutative [IsMulCommutative G]
    {x y z : ChabautyOrbitSpace G} (hxy : IsCotoralClass x y) (hyz : IsCotoralClass y z) :
    IsCotoralClass x z := by
  induction x using ChabautyOrbitSpace.ind with | h K =>
  induction y using ChabautyOrbitSpace.ind with | h L =>
  induction z using ChabautyOrbitSpace.ind with | h H =>
  obtain ⟨g₁, hg₁⟩ := isCotoralClass_mk_iff.mp hxy
  obtain ⟨g₂, hg₂⟩ := isCotoralClass_mk_iff.mp hyz
  refine isCotoralClass_mk_iff.mpr ⟨g₂ * g₁, ?_⟩
  rw [mul_smul]
  exact (hg₁.smul g₂).trans_of_isMulCommutative hg₂

/-- In any compact topological group `G`, if a closed subgroup `K` satisfies `c • K ≤ K` for some
`c : G`, then `c • K = K` (proved via Poincaré recurrence of powers of `c`). -/
theorem smul_eq_of_smul_le [CompactSpace G] {K : ChabautySubgroups G} {c : G} (hc : c • K ≤ K) :
    c • K = K := by
  have hsmul_mono : ∀ {A B : ChabautySubgroups G} (g : G), A ≤ B → g • A ≤ g • B :=
    fun {_ _} _ hAB _ hx ↦ hAB hx
  refine le_antisymm hc fun x hxK ↦ ?_
  have hc_pow : ∀ n : ℕ, 1 ≤ n → c ^ n • K ≤ c • K := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [pow_succ', mul_smul]
      exact hsmul_mono c (ih.trans hc)
  have hclosed : IsClosed ((c • K : ChabautySubgroups G) : Set G) := (c • K).isClosed
  change x ∈ ((c • K : ChabautySubgroups G) : Set G)
  rw [← hclosed.closure_eq, mem_closure_iff]
  intro O hO hxO
  have hcont_c : Continuous (fun g : G ↦ g * x * g⁻¹) :=
    (continuous_id.mul continuous_const).mul continuous_inv
  have hU_mem : (fun g : G ↦ g * x * g⁻¹) ⁻¹' O ∈ 𝓝 (1 : G) :=
    hcont_c.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hxO)
  obtain ⟨U, hUO, hU_open, h1U⟩ := _root_.mem_nhds_iff.mp hU_mem
  have hmul_nhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
      (by simpa using hU_open.mem_nhds h1U)
  rw [nhds_prod_eq, mem_prod_iff] at hmul_nhds
  obtain ⟨V₁, hV₁, V₂, hV₂, hVsub⟩ := hmul_nhds
  let V : Set G := interior (V₁ ∩ V₂)
  have hV_open : IsOpen V := isOpen_interior
  have h1V : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr (inter_mem hV₁ hV₂)
  have hV_prod : ∀ u ∈ V, ∀ v ∈ V, u * v⁻¹ ∈ U := fun u hu v hv ↦
    hVsub (mk_mem_prod (interior_subset hu).1 (interior_subset hv).2)
  have _ : (Filter.map (fun n : ℕ ↦ c ^ n) Filter.atTop).NeBot := Filter.atTop_neBot.map _
  obtain ⟨z, -, hz⟩ :=
    isCompact_univ.exists_clusterPt (f := Filter.map (fun n : ℕ ↦ c ^ n) Filter.atTop) (by simp)
  let W : Set G := (fun y : G ↦ y * z⁻¹) ⁻¹' V
  have hW_nhds : W ∈ 𝓝 z :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hV_open.mem_nhds h1V)
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, c ^ n ∈ W :=
    Filter.frequently_map.mp (clusterPt_iff_frequently.mp hz W hW_nhds)
  obtain ⟨m, hm⟩ := hfreq.exists
  obtain ⟨n, hn, hn_gt⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop (m + 1))).exists
  have hk_pos : 1 ≤ n - m := Nat.sub_pos_of_lt hn_gt
  have hck_U : c ^ (n - m) ∈ U := by
    have hpow_eq : c ^ (n - m) = (c ^ n * z⁻¹) * (c ^ m * z⁻¹)⁻¹ := by
      have hm_le : m ≤ n := Nat.le_of_succ_le hn_gt
      calc c ^ (n - m) = c ^ (n - m) * c ^ m * (c ^ m)⁻¹ := by group
        _ = c ^ ((n - m) + m) * (c ^ m)⁻¹ := by rw [pow_add]
        _ = c ^ n * (c ^ m)⁻¹ := by rw [Nat.sub_add_cancel hm_le]
        _ = (c ^ n * z⁻¹) * (c ^ m * z⁻¹)⁻¹ := by group
    rw [hpow_eq]
    exact hV_prod _ hn _ hm
  refine ⟨c ^ (n - m) * x * (c ^ (n - m))⁻¹, hUO hck_U, ?_⟩
  refine hc_pow (n - m) hk_pos ?_
  rw [ChabautySubgroups.mem_smul_iff]
  simpa [mul_assoc] using hxK

/-- Antisymmetry of `ChabautyOrbitSpace.IsCotoralClass` when `G` is compact. -/
theorem IsCotoralClass.antisymm [CompactSpace G] {x y : ChabautyOrbitSpace G}
    (hxy : IsCotoralClass x y) (hyx : IsCotoralClass y x) : x = y := by
  have hsmul_mono : ∀ {A B : ChabautySubgroups G} (g : G), A ≤ B → g • A ≤ g • B :=
    fun {_ _} _ hAB _ hx ↦ hAB hx
  induction x using ChabautyOrbitSpace.ind with | h K =>
  induction y using ChabautyOrbitSpace.ind with | h H =>
  obtain ⟨g₁, hg₁⟩ := isCotoralClass_mk_iff.mp hxy
  obtain ⟨g₂, hg₂⟩ := isCotoralClass_mk_iff.mp hyx
  have hsub : (g₂ * g₁) • K ≤ K := by
    rw [mul_smul]
    exact (hsmul_mono g₂ hg₁.le).trans hg₂.le
  have heq : (g₂ * g₁) • K = K := smul_eq_of_smul_le hsub
  have hg₁_eq : g₁ • K = H := by
    refine le_antisymm hg₁.le fun x hxH ↦ ?_
    have hx1 : g₂ * x * g₂⁻¹ ∈ g₂ • H := by
      simpa [ChabautySubgroups.mem_smul_iff, mul_assoc] using hxH
    have hx2 : g₂ * x * g₂⁻¹ ∈ K := hg₂.le hx1
    have hxK : g₂ * x * g₂⁻¹ ∈ (g₂ * g₁) • K := heq.symm ▸ hx2
    rw [ChabautySubgroups.mem_smul_iff] at hxK ⊢
    simpa [mul_assoc] using hxK
  exact mk_eq_mk_iff_exists_smul.mpr ⟨g₁, hg₁_eq⟩

/-- Antisymmetry of `ChabautyOrbitSpace.IsCotoralClass` when `G` is commutative. -/
theorem IsCotoralClass.antisymm_of_isMulCommutative [IsMulCommutative G]
    {x y : ChabautyOrbitSpace G} (hxy : IsCotoralClass x y) (hyx : IsCotoralClass y x) :
    x = y := by
  induction x using ChabautyOrbitSpace.ind with | h K =>
  induction y using ChabautyOrbitSpace.ind with | h H =>
  obtain ⟨g₁, hg₁⟩ := isCotoralClass_mk_iff.mp hxy
  obtain ⟨g₂, hg₂⟩ := isCotoralClass_mk_iff.mp hyx
  have hsmul : ∀ (g : G) (L : ChabautySubgroups G), g • L = L := fun g L ↦ by
    refine SetLike.ext fun a ↦ ?_
    rw [ChabautySubgroups.mem_smul_iff, mul_comm' g⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]
  rw [hsmul] at hg₁ hg₂
  exact congr_arg mk (hg₁.antisymm hg₂)

/-- The cotoral partial order on `ChabautyOrbitSpace G` for any compact topological group `G`. -/
@[instance_reducible] def cotoralPartialOrder [CompactSpace G] :
    PartialOrder (ChabautyOrbitSpace G) where
  le := IsCotoralClass
  le_refl := IsCotoralClass.refl
  le_trans _ _ _ := IsCotoralClass.trans
  le_antisymm _ _ := IsCotoralClass.antisymm

/-- `ChabautyOrbitSpace.mapIncl H` preserves `IsCotoralClass`. -/
theorem IsCotoralClass.mapIncl (H : ClosedSubgroup G)
    {x y : ChabautyOrbitSpace H.toSubgroup}
    (h : IsCotoralClass x y) : IsCotoralClass (mapIncl H x) (mapIncl H y) := by
  induction x using ChabautyOrbitSpace.ind with | h K₁ =>
  induction y using ChabautyOrbitSpace.ind with | h K₂ =>
  obtain ⟨h₀, hh₀⟩ := isCotoralClass_mk_iff.mp h
  refine isCotoralClass_mk_iff.mpr ⟨(h₀ : G), ?_⟩
  rw [← ChabautySubgroups.mapIncl_smul]
  exact hh₀.mapIncl H

end CotoralClass

end ChabautyOrbitSpace

end TopologicalGroup
