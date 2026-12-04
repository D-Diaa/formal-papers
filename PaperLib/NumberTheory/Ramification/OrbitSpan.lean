module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Nakayama

/-!
# $p$-Group Modular Linear Independence and Nakayama Orbit Spanning

This module establishes modular linear independence modulo the maximal ideal and Nakayama orbit
spanning for finite $p$-groups acting $A$-linearly on modules over local commutative rings of
prime residue characteristic $p$, together with the free-rank linear independence criterion for
$G$-indexed spanning families and a concrete nontrivial 2-group orbit-spanning witness over
$\mathbb{F}_2$.

## Main declarations

- `IsPGroup.mem_maximalIdeal_of_sum_smul_mem`: if a finite $p$-group $G$ acts $A$-linearly on $M$,
  $J \le M$ is $G$-invariant, $\mathfrak{p}_A \cdot \alpha \subseteq J$, and
  $\sum_{g \in G} g \cdot \alpha \notin J$, then $\sum_{g \in G} a_g (g \cdot \alpha) \in J$
  forces $a_g \in \mathfrak{p}_A$ for all $g \in G$.
- `IsPGroup.span_orbit_eq_of_sum_notMem`: if $I \le M$ is a $G$-invariant $A$-submodule admitting
  a $G$-indexed $A$-basis and $\alpha \in I$ satisfies
  $\sum_{g \in G} g \cdot \alpha \notin \mathfrak{p}_A I$, then
  $I = \mathrm{span}_A\{g \cdot \alpha : g \in G\}$.
- `Module.Basis.linearIndependent_of_span_eq`: over a nontrivial commutative ring $A$, any
  $G$-indexed family spanning an $A$-submodule $I$ equipped with a $G$-indexed $A$-basis (`G`
  finite) is $A$-linearly independent.
- `IsPGroup.span_orbit_zpowers_swap_eq_top`: concrete nontrivial 2-group non-vacuity witness on
  $(\mathbb{Z}/2\mathbb{Z})^2$ realizing both `IsPGroup.span_orbit_eq_of_sum_notMem` and
  `Module.Basis.linearIndependent_of_span_eq`.

## Source correspondence

- Section (`\label{sec:galois_module_structure}`): module overview
- Proposition (`\label{prop:pgroup_orbit_span}`): `IsPGroup.mem_maximalIdeal_of_sum_smul_mem`,
  `IsPGroup.span_orbit_eq_of_sum_notMem`, `Module.Basis.linearIndependent_of_span_eq`,
  `IsPGroup.span_orbit_zpowers_swap_eq_top`
-/

private def orbitSpanMap (p : ℕ) {G W : Type*} [Group G] [Fintype G] [AddCommGroup W]
    [Module (ZMod p) W] [DistribMulAction G W] (w₀ : W) : (G → ZMod p) →ₗ[ZMod p] W where
  toFun f := ∑ g : G, f g • (g • w₀)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

@[simp]
private lemma orbitSpanMap_apply (p : ℕ) {G W : Type*} [Group G] [Fintype G] [AddCommGroup W]
    [Module (ZMod p) W] [DistribMulAction G W] (w₀ : W) (f : G → ZMod p) :
    orbitSpanMap p w₀ f = ∑ g : G, f g • (g • w₀) := rfl

private abbrev OrbitSpan (p : ℕ) {G W : Type*} [Group G] [Fintype G] [AddCommGroup W]
    [Module (ZMod p) W] [DistribMulAction G W] (w₀ : W) : Type _ :=
  LinearMap.range (orbitSpanMap p (G := G) w₀)

@[instance_reducible]
private def orbitSpanDistribMulAction (p : ℕ) {G W : Type*} [Group G] [Fintype G] [AddCommGroup W]
    [Module (ZMod p) W] [DistribMulAction G W] [SMulCommClass G (ZMod p) W] (w₀ : W) :
    DistribMulAction G (OrbitSpan p (G := G) w₀) where
  smul g x := ⟨g • x.1, by
    classical
    rcases x.2 with ⟨f, hfx⟩
    refine ⟨fun h ↦ f (g⁻¹ * h), ?_⟩
    rw [← hfx]
    simp only [orbitSpanMap_apply, Finset.smul_sum]
    refine Finset.sum_bij (fun h _ ↦ g⁻¹ * h) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun h _ ↦ ⟨g * h, Finset.mem_univ _, inv_mul_cancel_left g h⟩) fun h _ ↦ ?_
    rw [smul_comm g (f (g⁻¹ * h)), ← mul_smul, mul_inv_cancel_left]⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)

attribute [local instance] orbitSpanDistribMulAction

private structure LeftRegular (G R : Type*) where
  toFun : G → R

@[ext]
private lemma LeftRegular.ext {G R : Type*} {f₁ f₂ : LeftRegular G R}
    (h : ∀ g, f₁.toFun g = f₂.toFun g) : f₁ = f₂ := by
  cases f₁
  cases f₂
  simp only [mk.injEq]
  exact funext h

@[instance_reducible]
private def leftRegularAddCommGroup {G R : Type*} [AddCommGroup R] :
    AddCommGroup (LeftRegular G R) :=
  Equiv.addCommGroup ⟨LeftRegular.toFun, LeftRegular.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

attribute [local instance] leftRegularAddCommGroup

@[simp]
private lemma LeftRegular.toFun_zero {G R : Type*} [AddCommGroup R] (g : G) :
    (0 : LeftRegular G R).toFun g = 0 := rfl

@[simp]
private lemma LeftRegular.toFun_nsmul {G R : Type*} [AddCommGroup R] (n : ℕ)
    (f : LeftRegular G R) (g : G) : (n • f).toFun g = n • f.toFun g := rfl

@[instance_reducible]
private def leftRegularMulAction {G R : Type*} [Group G] : MulAction G (LeftRegular G R) where
  smul g f := ⟨fun h ↦ f.toFun (g⁻¹ * h)⟩
  one_smul _ := LeftRegular.ext fun _ ↦ by simp [HSMul.hSMul, SMul.smul]
  mul_smul _ _ _ := LeftRegular.ext fun _ ↦ by simp [HSMul.hSMul, SMul.smul, mul_assoc]

attribute [local instance] leftRegularMulAction

@[instance_reducible]
private def leftRegularDistribMulAction {G R : Type*} [Group G] [AddCommGroup R] :
    DistribMulAction G (LeftRegular G R) where
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] leftRegularDistribMulAction

@[instance_reducible]
private def leftRegularZModModule (p : ℕ) {G R : Type*} [Ring R] [CharP R p] :
    Module (ZMod p) (LeftRegular G R) :=
  AddCommGroup.zmodModule fun f ↦ LeftRegular.ext fun g ↦ by
    rw [LeftRegular.toFun_nsmul, LeftRegular.toFun_zero, nsmul_eq_mul, CharP.cast_eq_zero,
      zero_mul]

attribute [local instance] leftRegularZModModule

private theorem leftRegularSMulCommClass (p : ℕ) {G R : Type*} [Group G] [Ring R] [CharP R p] :
    SMulCommClass G (ZMod p) (LeftRegular G R) where
  smul_comm g c f := by
    rw [← ZMod.intCast_zmod_cast c, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact smul_comm g (ZMod.cast c : ℤ) f

attribute [local instance] leftRegularSMulCommClass

private noncomputable def basisModMaximalIdeal {A G M : Type*} [CommRing A] [IsLocalRing A]
    [Fintype G] [AddCommGroup M] [Module A M] {I : Submodule A M} (b : Module.Basis G A I)
    (v : G → I) :
    (G → IsLocalRing.ResidueField A) →ₗ[IsLocalRing.ResidueField A]
      (G → IsLocalRing.ResidueField A) where
  toFun c h := ∑ g : G, c g * IsLocalRing.residue A (b.repr (v g) h)
  map_add' _ _ := by ext h; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext h; simp [Finset.mul_sum, mul_assoc]

@[simp]
private lemma basisModMaximalIdeal_apply {A G M : Type*} [CommRing A] [IsLocalRing A] [Fintype G]
    [AddCommGroup M] [Module A M] {I : Submodule A M} (b : Module.Basis G A I)
    (v : G → I) (c : G → IsLocalRing.ResidueField A) (h : G) :
    basisModMaximalIdeal b v c h = ∑ g : G, c g * IsLocalRing.residue A (b.repr (v g) h) := rfl

private lemma coe_mem_smul_of_repr_mem {A G M : Type*} [CommRing A] [Finite G]
    [AddCommGroup M] [Module A M] {I : Submodule A M} (b : Module.Basis G A I)
    (J : Ideal A) {x : I} (hx : ∀ h : G, b.repr x h ∈ J) : (x : M) ∈ J • I := by
  cases nonempty_fintype G
  rw [congrArg Subtype.val (b.sum_repr x).symm, AddSubmonoidClass.coe_finsetSum]
  exact Submodule.sum_mem (J • I) fun h _ ↦ Submodule.smul_mem_smul (hx h) (b h).2

public section

namespace IsPGroup

open MulAction IsLocalRing

/-- If a finite $p$-group $G$ acts $A$-linearly on $M$ over a local commutative ring $A$ whose
residue field $A / \mathfrak{p}_A$ has characteristic $p$, $J \le M$ is $G$-invariant,
$\mathfrak{p}_A \cdot \alpha \subseteq J$, and $\sum_{g \in G} g \cdot \alpha \notin J$, then
$\sum_{g \in G} a_g \cdot (g \cdot \alpha) \in J$ implies $a_g \in \mathfrak{p}_A$ for all
$g \in G$. -/
theorem mem_maximalIdeal_of_sum_smul_mem {p : ℕ} [Fact p.Prime] {A G M : Type*} [CommRing A]
    [IsLocalRing A] [CharP (A ⧸ IsLocalRing.maximalIdeal A) p] [Group G] [Fintype G]
    (hG : IsPGroup p G) [AddCommGroup M] [Module A M] [DistribMulAction G M]
    [SMulCommClass G A M] {J : Submodule A M} (hJ : ∀ (g : G) {x : M}, x ∈ J → g • x ∈ J)
    {α : M} (hαMax : ∀ a ∈ IsLocalRing.maximalIdeal A, a • α ∈ J)
    (hαSum : ∑ g : G, g • α ∉ J) {a : G → A} (ha : ∑ g : G, a g • (g • α) ∈ J) (g : G) :
    a g ∈ IsLocalRing.maximalIdeal A := by
  classical
  let w₀ : LeftRegular G (A ⧸ maximalIdeal A) :=
    ⟨fun h ↦ Ideal.Quotient.mk (maximalIdeal A) (a h)⟩
  let S : AddSubmonoid (LeftRegular G (A ⧸ maximalIdeal A)) :=
    { carrier := {c | ∃ b : G → A, (∀ h, Ideal.Quotient.mk (maximalIdeal A) (b h) = c.toFun h) ∧
        ∑ h : G, b h • (h • α) ∈ J}
      zero_mem' := ⟨0, fun _ ↦ map_zero _, by simp⟩
      add_mem' := fun ⟨b₁, hb₁, hsum₁⟩ ⟨b₂, hb₂, hsum₂⟩ ↦
        ⟨b₁ + b₂, fun h ↦ by rw [Pi.add_apply, map_add, hb₁ h, hb₂ h]; rfl, by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          exact J.add_mem hsum₁ hsum₂⟩ }
  have hP_smul (σ : G) : σ • w₀ ∈ S := by
    refine ⟨fun h ↦ a (σ⁻¹ * h), fun _ ↦ rfl, ?_⟩
    have hsum_eq : ∑ h : G, a (σ⁻¹ * h) • (h • α) = σ • ∑ h : G, a h • (h • α) := by
      rw [Finset.smul_sum]
      refine Finset.sum_bij (fun h _ ↦ σ⁻¹ * h) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun h _ ↦ ⟨σ * h, Finset.mem_univ _, inv_mul_cancel_left σ h⟩) fun h _ ↦ ?_
      rw [smul_comm σ (a (σ⁻¹ * h)), ← mul_smul, mul_inv_cancel_left]
    exact hsum_eq ▸ hJ σ ha
  have hlift (w : OrbitSpan p (G := G) w₀) : w.1 ∈ S := by
    rcases w.2 with ⟨f, hfw⟩
    rw [← hfw]
    refine S.sum_mem fun σ _ ↦ ?_
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (f σ)
    rw [← hn, Nat.cast_smul_eq_nsmul]
    exact S.nsmul_mem (hP_smul σ) n
  have hfix_zero (w : OrbitSpan p (G := G) w₀) (hfix : ∀ σ : G, σ • w = w) : w = 0 := by
    have hconst (h : G) : w.1.toFun h = w.1.toFun 1 := by
      simpa [HSMul.hSMul, SMul.smul] using (congrArg (fun x ↦ x.1.toFun h) (hfix h)).symm
    obtain ⟨b, hb, hsum⟩ := hlift w
    have hb_mem (h : G) : b h - b 1 ∈ maximalIdeal A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hb h, hb 1, hconst h, sub_self]
    have hdiff_mem : ∑ h : G, (b h - b 1) • (h • α) ∈ J :=
      J.sum_mem fun h _ ↦ smul_comm h (b h - b 1) α ▸ hJ h (hαMax _ (hb_mem h))
    have hb1_sum : b 1 • ∑ h : G, h • α ∈ J := by
      have heq : ∑ h : G, b 1 • (h • α) =
          ∑ h : G, b h • (h • α) - ∑ h : G, (b h - b 1) • (h • α) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun h _ ↦ by rw [sub_smul, sub_sub_cancel]
      rw [Finset.smul_sum, heq]
      exact J.sub_mem hsum hdiff_mem
    by_cases hb1 : b 1 ∈ maximalIdeal A
    · refine Subtype.ext (LeftRegular.ext fun h ↦ ?_)
      rw [Submodule.coe_zero, LeftRegular.toFun_zero, hconst h, ← hb 1,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hb1
    · obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp hb1
      have := J.smul_mem (↑u⁻¹ : A) hb1_sum
      rw [← hu, ← mul_smul, Units.inv_mul, one_smul] at this
      exact (hαSum this).elim
  have : Finite (OrbitSpan p (G := G) w₀) := Set.Finite.to_subtype (Set.finite_range _)
  have hsub : Subsingleton (OrbitSpan p (G := G) w₀) := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨n, hn0, hncard⟩ :=
      (ZModModule.isPGroup_multiplicative p (OrbitSpan p (G := G) w₀)).nontrivial_iff_card.mp hns
    have hdvd : p ∣ Nat.card (OrbitSpan p (G := G) w₀) := hncard ▸ dvd_pow_self p hn0.ne'
    obtain ⟨w, hw, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      (OrbitSpan p (G := G) w₀) hdvd (by simp [mem_fixedPoints] : (0 : OrbitSpan p w₀) ∈ _)
    exact hne (hfix_zero w (mem_fixedPoints.mp hw)).symm
  have hw₀ : w₀ ∈ LinearMap.range (orbitSpanMap p (G := G) w₀) :=
    ⟨Pi.single 1 1, by simp [orbitSpanMap_apply]⟩
  have hw₀_zero : w₀ = 0 :=
    congrArg Subtype.val (Subsingleton.elim (⟨w₀, hw₀⟩ : OrbitSpan p (G := G) w₀) 0)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun x ↦ x.toFun g) hw₀_zero)

/-- If a finite $p$-group $G$ acts $A$-linearly on $M$ over a local commutative ring $A$ whose
residue field $A / \mathfrak{p}_A$ has characteristic $p$, $I \le M$ is a $G$-invariant
$A$-submodule admitting a $G$-indexed $A$-basis, and $\alpha \in I$ satisfies
$\sum_{g \in G} g \cdot \alpha \notin \mathfrak{p}_A \cdot I$, then
$I = \mathrm{span}_A\{g \cdot \alpha : g \in G\}$. -/
theorem span_orbit_eq_of_sum_notMem {p : ℕ} [Fact p.Prime] {A G M : Type*} [CommRing A]
    [IsLocalRing A] [CharP (A ⧸ IsLocalRing.maximalIdeal A) p] [Group G] [Fintype G]
    (hG : IsPGroup p G) [AddCommGroup M] [Module A M] [DistribMulAction G M]
    [SMulCommClass G A M] {I : Submodule A M} (hI : ∀ (g : G) {x : M}, x ∈ I → g • x ∈ I)
    (b : Module.Basis G A I) {α : M} (hα : α ∈ I)
    (hαSum : ∑ g : G, g • α ∉ IsLocalRing.maximalIdeal A • I) :
    I = Submodule.span A (Set.range fun g : G ↦ g • α) := by
  let v : G → I := fun g ↦ ⟨g • α, hI g hα⟩
  have hsmul_I (g : G) {x : M} (hx : x ∈ maximalIdeal A • I) : g • x ∈ maximalIdeal A • I :=
    Submodule.smul_induction_on hx
      (fun a ha y hy ↦ smul_comm g a y ▸ Submodule.smul_mem_smul ha (hI g hy))
      (fun x₁ x₂ ih₁ ih₂ ↦ smul_add g x₁ x₂ ▸ (maximalIdeal A • I).add_mem ih₁ ih₂)
  let out (c : G → ResidueField A) (g : G) : A := Quotient.out (c g)
  have hout_res (c : G → ResidueField A) : (fun g ↦ residue A (out c g)) = c :=
    funext fun g ↦ Quotient.out_eq (c g)
  have hrepr_res (c : G → ResidueField A) (h : G) :
      residue A (b.repr (∑ g : G, out c g • v g) h) = basisModMaximalIdeal b v c h := by
    conv_rhs => rw [← hout_res c]
    simp [basisModMaximalIdeal_apply, map_sum]
  have hinj : Function.Injective (basisModMaximalIdeal b v) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hrepr_mem (h : G) : b.repr (∑ g : G, out c g • v g) h ∈ maximalIdeal A :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((hrepr_res c h).trans (by rw [hc]; rfl))
    have hsum_mem : ∑ g : G, out c g • (g • α) ∈ maximalIdeal A • I := by
      simpa [AddSubmonoidClass.coe_finsetSum] using
        coe_mem_smul_of_repr_mem b (maximalIdeal A) hrepr_mem
    ext g
    rw [← congrFun (hout_res c) g, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_maximalIdeal_of_sum_smul_mem hG hsmul_I
        (fun r hr ↦ Submodule.smul_mem_smul hr hα) hαSum hsum_mem g)
  have hsurj : Function.Surjective (basisModMaximalIdeal b v) :=
    LinearMap.injective_iff_surjective.mp hinj
  have hfg : I.FG := by
    have : Module.Finite A I := Module.Finite.of_basis b
    simpa using (Module.Finite.fg_top (R := A) (M := I)).map I.subtype
  set N := Submodule.span A (Set.range fun g : G ↦ g • α)
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson hfg
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge fun y hy ↦ ?_)
    (Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hI g hα))
  let y' : I := ⟨y, hy⟩
  obtain ⟨c, hc⟩ := hsurj (fun h ↦ residue A (b.repr y' h))
  have hdiff_repr (h : G) : b.repr (y' - ∑ g : G, out c g • v g) h ∈ maximalIdeal A := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hsub : residue A (b.repr (y' - ∑ g : G, out c g • v g) h) = 0 := by
      rw [map_sub, Finsupp.sub_apply, map_sub, hrepr_res c h, hc, sub_self]
    exact hsub
  have hdiff_mem : y - ∑ g : G, out c g • (g • α) ∈ maximalIdeal A • I := by
    simpa [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum] using
      coe_mem_smul_of_repr_mem b (maximalIdeal A) hdiff_repr
  have hsum_N : ∑ g : G, out c g • (g • α) ∈ N :=
    N.sum_mem fun g _ ↦ N.smul_mem (out c g) (Submodule.subset_span ⟨g, rfl⟩)
  exact (add_sub_cancel (∑ g : G, out c g • (g • α)) y) ▸ Submodule.add_mem_sup hsum_N hdiff_mem

end IsPGroup

namespace Module.Basis

/-- Over a nontrivial commutative ring $A$, any $G$-indexed family spanning an $A$-submodule $I$
equipped with a $G$-indexed $A$-basis ($G$ finite) is $A$-linearly independent. -/
theorem linearIndependent_of_span_eq {A G M : Type*} [CommRing A] [Nontrivial A] [Finite G]
    [AddCommGroup M] [Module A M] {I : Submodule A M} (b : Module.Basis G A I) {v : G → M}
    (hspan : I = Submodule.span A (Set.range v)) : LinearIndependent A v := by
  cases nonempty_fintype G
  let v' : G → I := fun g ↦ ⟨v g, hspan ▸ Submodule.subset_span ⟨g, rfl⟩⟩
  have htop : (⊤ : Submodule A I) ≤ Submodule.span A (Set.range v') := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ (Submodule.span A (Set.range v')).map I.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hspan ▸ hx
    rcases hx' with ⟨y, hy, hy_eq⟩
    exact (Subtype.ext hy_eq : y = ⟨x, hx⟩) ▸ hy
  exact (linearIndependent_of_top_le_span_of_card_eq_finrank htop
    (Module.finrank_eq_card_basis b).symm).map' I.subtype (Submodule.ker_subtype I)

end Module.Basis

namespace IsPGroup

/-- Concrete nontrivial 2-group non-vacuity witness: the order-2 coordinate-swap subgroup acting
on $(\mathbb{Z}/2\mathbb{Z})^2$ over $\mathbb{Z}/2\mathbb{Z}$ spans $\top$ from the standard basis
vector $e_0$ with $\mathbb{Z}/2\mathbb{Z}$-linearly independent orbit. -/
theorem span_orbit_zpowers_swap_eq_top :
    Nontrivial
      (Subgroup.zpowers
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (0 : Fin 2) 1))) ∧
    (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) =
      Submodule.span (ZMod 2)
        (Set.range fun g : Subgroup.zpowers
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (0 : Fin 2) 1)) ↦
            g • (Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) ∧
    LinearIndependent (ZMod 2)
      (fun g : Subgroup.zpowers
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (0 : Fin 2) 1)) ↦
          g • (Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set τ : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (0 : Fin 2) 1)
  set H := Subgroup.zpowers τ
  set α : Fin 2 → ZMod 2 := Pi.single (0 : Fin 2) (1 : ZMod 2)
  have hτ_α : (τ α) 0 = 0 := by simp [τ, α]
  have h1_α : ((1 : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) α) 0 = 1 := by simp [α]
  have hτ_ne : τ ≠ 1 := fun h ↦ by
    have := congrArg (fun f : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) ↦ (f α) 0) h
    rw [hτ_α, h1_α] at this
    exact zero_ne_one this
  let g₁ : H := ⟨τ, Subgroup.mem_zpowers τ⟩
  have hg₁_ne : (1 : H) ≠ g₁ := fun h ↦ hτ_ne (congrArg Subtype.val h).symm
  have hnt : Nontrivial H := ⟨1, g₁, hg₁_ne⟩
  have hτ_sq : τ ^ 2 = 1 := by
    ext f i
    change f (Equiv.swap 0 1 (Equiv.swap 0 1 i)) = f i
    rw [Equiv.swap_apply_self]
  let toH : Fin 2 → H := ![1, g₁]
  have hbij : Function.Bijective toH := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact (hg₁_ne hij).elim
      · exact (hg₁_ne hij.symm).elim
      · rfl
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' k
      · refine ⟨0, Subtype.ext ?_⟩
        change (1 : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) = τ ^ (2 * q)
        rw [zpow_mul, zpow_two, ← sq, hτ_sq, one_zpow]
      · refine ⟨1, Subtype.ext ?_⟩
        change τ = τ ^ (2 * q + 1)
        rw [zpow_add, zpow_one, zpow_mul, zpow_two, ← sq, hτ_sq, one_zpow, one_mul]
  let e : Fin 2 ≃ H := Equiv.ofBijective toH hbij
  let instFH : Fintype H := Fintype.ofEquiv (Fin 2) e
  have hmax_zero (r : ZMod 2) : r ∈ IsLocalRing.maximalIdeal (ZMod 2) ↔ r = 0 :=
    ⟨fun hr ↦ by
      by_contra hr0
      exact (IsLocalRing.maximalIdeal.isMaximal (ZMod 2)).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hr (IsUnit.mk0 r hr0)),
      fun hr ↦ hr ▸ zero_mem _⟩
  have hG : IsPGroup 2 H := IsPGroup.of_card (p := 2) (n := 1) (by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_fin, pow_one])
  have : CharP (ZMod 2 ⧸ IsLocalRing.maximalIdeal (ZMod 2)) 2 :=
    ⟨fun n ↦ by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, hmax_zero,
        CharP.cast_eq_zero_iff (ZMod 2) 2]⟩
  let b : Module.Basis H (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :=
    ((Pi.basisFun (ZMod 2) (Fin 2)).map (LinearEquiv.ofTop ⊤ rfl).symm).reindex e
  have hsum_notMem : ∑ g : H, g • α ∉
      IsLocalRing.maximalIdeal (ZMod 2) • (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
    intro hmem
    have hbot : IsLocalRing.maximalIdeal (ZMod 2) •
        (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≤ ⊥ := by
      refine Submodule.smul_le.mpr fun r hr x _ ↦ ?_
      simp [(hmax_zero r).mp hr]
    have hsum0 : ∑ g : H, g • α = 0 := (Submodule.mem_bot (R := ZMod 2)).mp (hbot hmem)
    have heval := congrFun hsum0 0
    rw [← e.sum_comp, Fin.sum_univ_two] at heval
    change ((1 : H) • α + g₁ • α) 0 = 0 at heval
    have hval : ((1 : H) • α + g₁ • α) 0 = 1 := by
      simp only [Pi.add_apply, one_smul]
      change α 0 + (τ α) 0 = 1
      rw [hτ_α, add_zero]
      simp [α]
    exact one_ne_zero (hval.symm.trans heval)
  have hspan : (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) =
      Submodule.span (ZMod 2) (Set.range fun g : H ↦ g • α) :=
    span_orbit_eq_of_sum_notMem hG (fun _ _ _ ↦ Submodule.mem_top) b Submodule.mem_top hsum_notMem
  exact ⟨hnt, hspan, b.linearIndependent_of_span_eq hspan⟩

end IsPGroup
