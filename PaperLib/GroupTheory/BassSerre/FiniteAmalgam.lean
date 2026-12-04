module

public import PaperLib.GroupTheory.Geometric.SubgroupSeparability
public import PaperLib.GroupTheory.Pushout.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.ResiduallyFinite
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge
import PaperLib.GroupTheory.BassSerre.SegmentSplitting
import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
import PaperLib.GroupTheory.FreeGroup.HallSeparability
import PaperLib.GroupTheory.Pushout.Amalgamated
import Mathlib.GroupTheory.Schreier

/-!
# Amalgamated Products of Finite Groups

This module proves the virtual freeness, subgroup separability (`Group.IsLERF`), residual
finiteness, and proper-case infiniteness theorems for amalgamated free products of finite groups
(Serre, *Trees*, §II.2.6, Proposition 11; Karrass–Pietrowski–Solitar, 1973), under standard Lean
axioms, on both `Monoid.PushoutI (TauCeti.GraphOfGroups.segmentMaps f g hf hg)` and arbitrary
universe-polymorphic pushout squares `Group.IsPushoutSquare`.

Given injective group homomorphisms `f : C →* A` and `g : C →* B`, right-coset transversals of
`f.range` and `g.range` produce a permutation representation of `A ∗_C B` that is injective on
both vertex factors `A` and `B` and lands in `Equiv.Perm (Fin m)` when `A` and `B` are finite. By
Bass–Serre theory on `Monoid.PushoutI.bassSerreGTree`, the kernel of any factor-faithful
homomorphism out of `A ∗_C B` intersects every vertex stabilizer trivially and is therefore a free
group. Combining this with Schreier's lemma and M. Hall's subgroup separability theorem for free
groups shows that every amalgamated free product of finite groups is finitely generated, virtually
finitely generated free, `Group.IsLERF`, and `Group.ResiduallyFinite`.

## Main declarations

- `Monoid.PushoutI.exists_hom_perm_injective`,
  `Monoid.PushoutI.exists_hom_perm_fin_injective_of_finite`:
  factor-faithful coset-permutation representations of `A ∗_C B` into `Equiv.Perm X` and, for
  finite `A` and `B`, into `Equiv.Perm (Fin m)`.
- `Monoid.PushoutI.inf_ker_of_range_eq_bot`,
  `Monoid.PushoutI.isFreeGroup_ker_of_injective_of`:
  free-kernel theorem for homomorphisms out of `A ∗_C B` injective on both vertex factors.
- `Monoid.PushoutI.fg_segmentMaps_of_fg`, `Monoid.PushoutI.fg_segmentMaps_of_finite`,
  `Monoid.PushoutI.exists_normal_finiteIndex_free_subgroup_of_finite`,
  `Monoid.PushoutI.isLERF_segmentMaps_of_finite`,
  `Monoid.PushoutI.residuallyFinite_segmentMaps_of_finite`:
  finite generation, normal finite-index finitely generated free subgroup, subgroup separability,
  and residual finiteness of finite amalgams.
- `Monoid.PushoutI.infinite_of_range_ne_top`,
  `Monoid.PushoutI.infinite_segmentMaps_of_range_ne_top`,
  `Monoid.PushoutI.infinite_and_residuallyFinite_of_finite`:
  infiniteness of proper indexed pushouts and proper amalgams (`f.range ≠ ⊤`, `g.range ≠ ⊤`), and
  an infinite normal free kernel with nontrivial finite quotient in the finite proper case.
- `Group.IsPushoutSquare.fg_of_fg`,
  `Group.IsPushoutSquare.exists_hom_perm_fin_injective_of_finite`,
  `Group.IsPushoutSquare.exists_normal_finiteIndex_free_subgroup_of_finite`,
  `Group.IsPushoutSquare.isLERF_of_finite`,
  `Group.IsPushoutSquare.residuallyFinite_of_finite`,
  `Group.IsPushoutSquare.infinite_of_range_ne_top`,
  `Group.IsPushoutSquare.infinite_and_residuallyFinite_of_finite`:
  universe-polymorphic transfers to universal pushout squares of groups.
- `Monoid.PushoutI.exists_nontrivial_finite_amalgam_zmod_four_six`,
  `Monoid.PushoutI.finite_segmentMaps_id_left`:
  concrete example on $(\mathbb{Z}/4\mathbb{Z}) *_{\mathbb{Z}/2\mathbb{Z}}
  (\mathbb{Z}/6\mathbb{Z})$ and sharpness of `f.range ≠ ⊤`.
-/

public section

universe u u₀ u₁ u₂ w x

namespace Monoid.PushoutI

open TauCeti

/-! ### Part 1: Coset-permutation representations and free kernels -/

section CosetPermutation

private def segmentLift {C : Type x} {A B : Type w} {Q : Type*} [Group C] [Group A] [Group B]
    [Group Q] (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
    (ρA : A →* Q) (ρB : B →* Q) (hcomm : ρA.comp f = ρB.comp g) :
    Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) →* Q :=
  Monoid.PushoutI.lift
    (fun v : SerreGraph.segment.V ↦
      Bool.rec (motive := fun v : SerreGraph.segment.V ↦
        (GraphOfGroups.segment f g hf hg).vertexGroup v →* Q) ρA ρB v)
    (ρA.comp f)
    (fun v ↦ by
      cases v
      · rw [GraphOfGroups.segmentMaps_false]
        rfl
      · rw [GraphOfGroups.segmentMaps_true]
        exact hcomm.symm)

private theorem segmentLift_apply_false {C : Type x} {A B : Type w} {Q : Type*}
    [Group C] [Group A] [Group B] [Group Q]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
    (ρA : A →* Q) (ρB : B →* Q) (hcomm : ρA.comp f = ρB.comp g) (a : A) :
    segmentLift f g hf hg ρA ρB hcomm
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg)
        (false : SerreGraph.segment.V) a) = ρA a :=
  Monoid.PushoutI.lift_of (G := (GraphOfGroups.segment f g hf hg).vertexGroup) _ _ _
    (i := (false : SerreGraph.segment.V)) a

private theorem segmentLift_apply_true {C : Type x} {A B : Type w} {Q : Type*}
    [Group C] [Group A] [Group B] [Group Q]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
    (ρA : A →* Q) (ρB : B →* Q) (hcomm : ρA.comp f = ρB.comp g) (b : B) :
    segmentLift f g hf hg ρA ρB hcomm
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg)
        (true : SerreGraph.segment.V) b) = ρB b :=
  Monoid.PushoutI.lift_of (G := (GraphOfGroups.segment f g hf hg).vertexGroup) _ _ _
    (i := (true : SerreGraph.segment.V)) b

private theorem segmentMaps_injective {C : Type x} {A B : Type w} [Group C] [Group A] [Group B]
    {f : C →* A} {g : C →* B} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ v : SerreGraph.segment.V, Function.Injective (GraphOfGroups.segmentMaps f g hf hg v) := by
  intro v x y hxy
  cases v
  · rw [GraphOfGroups.segmentMaps_false] at hxy
    exact hf hxy
  · rw [GraphOfGroups.segmentMaps_true] at hxy
    exact hg hxy

private def leftMulProdHom (A : Type*) [Group A] (Y : Type*) : A →* Equiv.Perm (A × Y) where
  toFun a := Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl Y)
  map_one' := by ext ⟨_, _⟩ <;> simp
  map_mul' _ _ := by ext ⟨_, _⟩ <;> simp [mul_assoc]

private theorem leftMulProdHom_injective (A : Type*) [Group A] (Y : Type*) [Nonempty Y] :
    Function.Injective (leftMulProdHom A Y) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  intro a₁ a₂ h
  have heval := congrArg Prod.fst (Equiv.congr_fun h (1, y₀))
  simpa [leftMulProdHom] using heval

private noncomputable def cosetFactorEquiv {C : Type x} {A : Type w} [Group C] [Group A]
    (f : C →* A) (hf : Function.Injective f) {T : Set A}
    (hT : Subgroup.IsComplement f.range T) (Y : Type*) :
    C × ↥T × Y ≃ A × Y :=
  (Equiv.prodAssoc C ↥T Y).symm.trans
    (Equiv.prodCongr
      ((Equiv.prodCongr (MonoidHom.ofInjective hf).toEquiv (Equiv.refl ↥T)).trans hT.equiv.symm)
      (Equiv.refl Y))

private noncomputable def cosetFactorPermHom {C : Type x} {A : Type w} [Group C] [Group A]
    (f : C →* A) (hf : Function.Injective f) {T : Set A}
    (hT : Subgroup.IsComplement f.range T) (Y : Type*) :
    A →* Equiv.Perm (C × ↥T × Y) :=
  (Equiv.permCongrHom (cosetFactorEquiv f hf hT Y).symm).toMonoidHom.comp (leftMulProdHom A Y)

private theorem cosetFactorPermHom_injective {C : Type x} {A : Type w} [Group C] [Group A]
    (f : C →* A) (hf : Function.Injective f) {T : Set A}
    (hT : Subgroup.IsComplement f.range T) (Y : Type*) [Nonempty Y] :
    Function.Injective (cosetFactorPermHom f hf hT Y) :=
  (Equiv.permCongrHom _).injective.comp (leftMulProdHom_injective A Y)

private theorem cosetFactorPermHom_map_apply {C : Type x} {A : Type w} [Group C] [Group A]
    (f : C →* A) (hf : Function.Injective f) {T : Set A}
    (hT : Subgroup.IsComplement f.range T) (Y : Type*)
    (c₀ c : C) (s : ↥T) (y : Y) :
    cosetFactorPermHom f hf hT Y (f c₀) (c, s, y) = (c₀ * c, s, y) := by
  apply (cosetFactorEquiv f hf hT Y).injective
  simp only [cosetFactorPermHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  change leftMulProdHom A Y (f c₀) (f c * (s : A), y) = (f (c₀ * c) * (s : A), y)
  simp [leftMulProdHom, map_mul, mul_assoc]

private def swapSndTrd (α β γ : Type*) : α × β × γ ≃ α × γ × β where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def cosetSpanPermHom {C : Type x} {A B : Type w}
    [Group C] [Group A] [Group B]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
    {TA : Set A} {TB : Set B}
    (hTA : Subgroup.IsComplement f.range TA) (hTB : Subgroup.IsComplement g.range TB) :
    Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) →* Equiv.Perm (C × ↥TA × ↥TB) :=
  segmentLift f g hf hg
    (cosetFactorPermHom f hf hTA ↥TB)
    ((Equiv.permCongrHom (swapSndTrd C ↥TA ↥TB).symm).toMonoidHom.comp
      (cosetFactorPermHom g hg hTB ↥TA))
    (MonoidHom.ext fun c₀ ↦ Equiv.ext fun ⟨c, s, t⟩ ↦ by
      have hA_eq := cosetFactorPermHom_map_apply f hf hTA ↥TB c₀ c s t
      have hB_eq := cosetFactorPermHom_map_apply g hg hTB ↥TA c₀ c t s
      have hB_swap :
          ((Equiv.permCongrHom (swapSndTrd C ↥TA ↥TB).symm).toMonoidHom.comp
            (cosetFactorPermHom g hg hTB ↥TA)) (g c₀) (c, s, t) = (c₀ * c, s, t) := by
        change (swapSndTrd C ↥TA ↥TB).symm (cosetFactorPermHom g hg hTB ↥TA (g c₀) (c, t, s)) = _
        rw [hB_eq]
        rfl
      exact hA_eq.trans hB_swap.symm)

private theorem cosetSpanPermHom_injective {C : Type x} {A B : Type w}
    [Group C] [Group A] [Group B]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
    {TA : Set A} {TB : Set B}
    (hTA : Subgroup.IsComplement f.range TA) (h1A : (1 : A) ∈ TA)
    (hTB : Subgroup.IsComplement g.range TB) (h1B : (1 : B) ∈ TB) :
    Function.Injective
      (MonoidHom.comp (M := A) (cosetSpanPermHom f g hf hg hTA hTB)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)) ∧
    Function.Injective
      (MonoidHom.comp (M := B) (cosetSpanPermHom f g hf hg hTA hTB)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true)) := by
  have : Nonempty ↥TA := ⟨⟨1, h1A⟩⟩
  have : Nonempty ↥TB := ⟨⟨1, h1B⟩⟩
  refine ⟨fun a₁ a₂ h ↦ ?_, fun b₁ b₂ h ↦ ?_⟩
  · apply cosetFactorPermHom_injective f hf hTA ↥TB
    have h₁ : cosetSpanPermHom f g hf hg hTA hTB
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg)
          (false : SerreGraph.segment.V) a₁) =
        cosetFactorPermHom f hf hTA ↥TB a₁ :=
      segmentLift_apply_false f g hf hg _ _ _ a₁
    have h₂ : cosetSpanPermHom f g hf hg hTA hTB
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg)
          (false : SerreGraph.segment.V) a₂) =
        cosetFactorPermHom f hf hTA ↥TB a₂ :=
      segmentLift_apply_false f g hf hg _ _ _ a₂
    exact h₁.symm.trans (h.trans h₂)
  · apply (Equiv.permCongrHom (swapSndTrd C ↥TA ↥TB).symm).injective.comp
      (cosetFactorPermHom_injective g hg hTB ↥TA)
    have h₁ : cosetSpanPermHom f g hf hg hTA hTB
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg)
          (true : SerreGraph.segment.V) b₁) =
        ((Equiv.permCongrHom (swapSndTrd C ↥TA ↥TB).symm).toMonoidHom.comp
          (cosetFactorPermHom g hg hTB ↥TA)) b₁ :=
      segmentLift_apply_true f g hf hg _ _ _ b₁
    have h₂ : cosetSpanPermHom f g hf hg hTA hTB
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg)
          (true : SerreGraph.segment.V) b₂) =
        ((Equiv.permCongrHom (swapSndTrd C ↥TA ↥TB).symm).toMonoidHom.comp
          (cosetFactorPermHom g hg hTB ↥TA)) b₂ :=
      segmentLift_apply_true f g hf hg _ _ _ b₂
    exact h₁.symm.trans (h.trans h₂)

variable {C : Type x} {A B : Type w} [Group C] [Group A] [Group B]
  (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)

/-- **Factor-Faithful Coset-Permutation Representation**: for any injective group span
`f : C →* A`, `g : C →* B`, there exist a type `X` and a homomorphism from the amalgamated free
product `A ∗_C B` into `Equiv.Perm X` whose restrictions to both vertex factors `A` and `B` are
injective. -/
theorem exists_hom_perm_injective :
    ∃ (X : Type (max x w))
      (ψ : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) →* Equiv.Perm X),
      Function.Injective
        (MonoidHom.comp (M := A) ψ
          (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)) ∧
      Function.Injective
        (MonoidHom.comp (M := B) ψ
          (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true)) := by
  obtain ⟨TA, hTA, h1A⟩ := f.range.exists_isComplement_right 1
  obtain ⟨TB, hTB, h1B⟩ := g.range.exists_isComplement_right 1
  exact ⟨C × ↥TA × ↥TB, cosetSpanPermHom f g hf hg hTA hTB,
    cosetSpanPermHom_injective f g hf hg hTA h1A hTB h1B⟩

/-- **Finite Coset-Permutation Representation**: if `A` and `B` are finite groups and
`f : C →* A`, `g : C →* B` are injective, there exist `m : ℕ` and a homomorphism from `A ∗_C B`
into the finite symmetric group `Equiv.Perm (Fin m)` whose restrictions to both `A` and `B` are
injective. -/
theorem exists_hom_perm_fin_injective_of_finite [Finite A] [Finite B] :
    ∃ (m : ℕ)
      (ψ : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) →* Equiv.Perm (Fin m)),
      Function.Injective
        (MonoidHom.comp (M := A) ψ
          (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)) ∧
      Function.Injective
        (MonoidHom.comp (M := B) ψ
          (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true)) := by
  have : Finite C := Finite.of_injective f hf
  obtain ⟨TA, hTA, h1A⟩ := f.range.exists_isComplement_right 1
  obtain ⟨TB, hTB, h1B⟩ := g.range.exists_isComplement_right 1
  obtain ⟨m, ⟨eX⟩⟩ := Finite.exists_equiv_fin (C × ↥TA × ↥TB)
  obtain ⟨hL, hR⟩ := cosetSpanPermHom_injective f g hf hg hTA h1A hTB h1B
  exact ⟨m, (Equiv.permCongrHom eX).toMonoidHom.comp (cosetSpanPermHom f g hf hg hTA hTB),
    fun _ _ h ↦ hL ((Equiv.permCongrHom eX).injective h),
    fun _ _ h ↦ hR ((Equiv.permCongrHom eX).injective h)⟩

/-- If a homomorphism `ψ : A ∗_C B →* Q` is injective on both vertex factors `A` and `B`, then
`ψ.ker` intersects both embedded vertex subgroups `(of false).range` and `(of true).range`
trivially. -/
theorem inf_ker_of_range_eq_bot {Q : Type*} [Group Q]
    {f : C →* A} {g : C →* B} {hf : Function.Injective f} {hg : Function.Injective g}
    (ψ : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) →* Q)
    (hL : Function.Injective
      (MonoidHom.comp (M := A) ψ
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)))
    (hR : Function.Injective
      (MonoidHom.comp (M := B) ψ
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true))) :
    ψ.ker ⊓
      MonoidHom.range (G := A)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false) = ⊥ ∧
    ψ.ker ⊓
      MonoidHom.range (G := B)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true) = ⊥ := by
  let ιL : A →* Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) (false : SerreGraph.segment.V)
  let ιR : B →* Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) :=
    Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) (true : SerreGraph.segment.V)
  refine ⟨eq_bot_iff.mpr ?_, eq_bot_iff.mpr ?_⟩
  · intro x hx
    obtain ⟨hxker, a, rfl⟩ := Subgroup.mem_inf.mp hx
    rw [Subgroup.mem_bot]
    have hψa : (MonoidHom.comp (M := A) ψ ιL) a = (MonoidHom.comp (M := A) ψ ιL) 1 := by
      simpa only [MonoidHom.comp_apply, map_one] using MonoidHom.mem_ker.mp hxker
    exact (hL hψa) ▸ map_one ιL
  · intro x hx
    obtain ⟨hxker, b, rfl⟩ := Subgroup.mem_inf.mp hx
    rw [Subgroup.mem_bot]
    have hψb : (MonoidHom.comp (M := B) ψ ιR) b = (MonoidHom.comp (M := B) ψ ιR) 1 := by
      simpa only [MonoidHom.comp_apply, map_one] using MonoidHom.mem_ker.mp hxker
    exact (hR hψb) ▸ map_one ιR

private theorem inf_ker_stabilizer_smul_eq_bot {P Q : Type*} [Group P] [Group Q] {α : Type*}
    [MulAction P α] (ψ : P →* Q) {v₀ : α}
    (hv₀ : ψ.ker ⊓ MulAction.stabilizer P v₀ = ⊥) (p : P) :
    ψ.ker ⊓ MulAction.stabilizer P (p • v₀) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨hxJ, hxv⟩ := Subgroup.mem_inf.mp hx
  have hconjJ : p⁻¹ * x * p ∈ ψ.ker := by
    rw [MonoidHom.mem_ker] at hxJ ⊢
    simp [hxJ]
  have hconjS : p⁻¹ * x * p ∈ MulAction.stabilizer P v₀ := by
    rw [MulAction.mem_stabilizer_iff] at hxv ⊢
    calc
      (p⁻¹ * x * p) • v₀ = p⁻¹ • x • p • v₀ := by simp [mul_smul]
      _ = p⁻¹ • p • v₀ := by rw [hxv]
      _ = v₀ := inv_smul_smul p v₀
  have hmem : p⁻¹ * x * p ∈ (⊥ : Subgroup P) := hv₀ ▸ Subgroup.mem_inf.mpr ⟨hconjJ, hconjS⟩
  have h1 : p⁻¹ * x * p = 1 := Subgroup.mem_bot.mp hmem
  calc
    x = p * (p⁻¹ * x * p) * p⁻¹ := by group
    _ = 1 := by simp [h1]

/-- **Free-Kernel Theorem for Amalgamated Free Products**: if `ψ : A ∗_C B →* Q` is injective on
both vertex factors `A` and `B`, then `ψ.ker` acts freely on the Bass–Serre segment tree of
`A ∗_C B` and is therefore a free group. -/
theorem isFreeGroup_ker_of_injective_of {Q : Type*} [Group Q]
    {f : C →* A} {g : C →* B} {hf : Function.Injective f} {hg : Function.Injective g}
    (ψ : Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg) →* Q)
    (hL : Function.Injective
      (MonoidHom.comp (M := A) ψ
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false)))
    (hR : Function.Injective
      (MonoidHom.comp (M := B) ψ
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true))) :
    IsFreeGroup ψ.ker := by
  obtain ⟨hbotL, hbotR⟩ := inf_ker_of_range_eq_bot ψ hL hR
  let T := bassSerreGTree f g hf hg
  refine T.isFreeGroup_subgroup_of_inf_stabilizer_eq_bot ψ.ker fun v ↦ ?_
  rcases GTree.exists_smul_src_or_tgt_of_pretransitive (T := T)
    (bassSerreBaseDart f g hf hg) v with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · refine inf_ker_stabilizer_smul_eq_bot ψ ?_ p
    simpa [T, bassSerreGTree_src_baseDart, stabilizer_bassSerreLeftVertex] using hbotL
  · refine inf_ker_stabilizer_smul_eq_bot ψ ?_ p
    simpa [T, bassSerreGTree_tgt_baseDart, stabilizer_bassSerreRightVertex] using hbotR

end CosetPermutation

/-! ### Part 2: Virtual freeness, subgroup separability, and residual finiteness -/

section VirtuallyFree

variable {C : Type x} {A B : Type w} [Group C] [Group A] [Group B]
  (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)

/-- If `A` and `B` are finitely generated groups, then `A ∗_C B` is finitely generated. -/
theorem fg_segmentMaps_of_fg [Group.FG A] [Group.FG B] :
    Group.FG (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) := by
  let φ := GraphOfGroups.segmentMaps f g hf hg
  let ιL : A →* Monoid.PushoutI φ :=
    Monoid.PushoutI.of (φ := φ) (false : SerreGraph.segment.V)
  let ιR : B →* Monoid.PushoutI φ :=
    Monoid.PushoutI.of (φ := φ) (true : SerreGraph.segment.V)
  have hL : ιL.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective ιL.rangeRestrict_surjective)
  have hR : ιR.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective ιR.rangeRestrict_surjective)
  have htop : ιL.range ⊔ ιR.range = ⊤ :=
    @sup_range_of_eq_top _ _ _ (GraphOfGroups.segment f g hf hg).instGroupVertexGroup φ
  rw [Group.fg_def, ← htop]
  exact hL.sup hR

/-- If `A` and `B` are finite groups, then `A ∗_C B` is finitely generated. -/
theorem fg_segmentMaps_of_finite [Finite A] [Finite B] :
    Group.FG (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) := by
  have : Group.FG A := Monoid.fg_of_finite
  have : Group.FG B := Monoid.fg_of_finite
  exact fg_segmentMaps_of_fg f g hf hg

/-- **Karrass–Pietrowski–Solitar & Serre Finite Amalgam Theorem**: if `A` and `B` are finite
groups and `f : C →* A`, `g : C →* B` are injective, then `A ∗_C B` admits a normal finite-index
finitely generated free subgroup `J` intersecting both embedded vertex subgroups trivially. -/
theorem exists_normal_finiteIndex_free_subgroup_of_finite [Finite A] [Finite B] :
    ∃ J : Subgroup (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)),
      J.Normal ∧ J.FiniteIndex ∧ IsFreeGroup J ∧ Group.FG J ∧
      J ⊓ MonoidHom.range (G := A)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) false) = ⊥ ∧
      J ⊓ MonoidHom.range (G := B)
        (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps f g hf hg) true) = ⊥ := by
  obtain ⟨m, ψ, hL, hR⟩ := exists_hom_perm_fin_injective_of_finite f g hf hg
  have : Group.FG (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) :=
    fg_segmentMaps_of_finite f g hf hg
  have hfi : ψ.ker.FiniteIndex := by
    rw [← MonoidHom.comap_bot]
    infer_instance
  obtain ⟨hbotL, hbotR⟩ := inf_ker_of_range_eq_bot ψ hL hR
  exact ⟨ψ.ker, ψ.normal_ker, hfi, isFreeGroup_ker_of_injective_of ψ hL hR,
    Subgroup.fg_of_index_ne_zero (H := ψ.ker), hbotL, hbotR⟩

/-- **Subgroup Separability of Finite Amalgams**: every amalgamated free product `A ∗_C B` of
finite groups `A` and `B` along injective homomorphisms is `Group.IsLERF`. -/
theorem isLERF_segmentMaps_of_finite [Finite A] [Finite B] :
    Group.IsLERF (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) := by
  obtain ⟨J, _, hfi, hfree, _, _, _⟩ :=
    exists_normal_finiteIndex_free_subgroup_of_finite f g hf hg
  exact Group.IsLERF.of_finiteIndex J

/-- **Residual Finiteness of Finite Amalgams** (Baumslag; Serre, *Trees*, §II.2.6): every
amalgamated free product `A ∗_C B` of finite groups `A` and `B` along injective homomorphisms is
residually finite. -/
theorem residuallyFinite_segmentMaps_of_finite [Finite A] [Finite B] :
    Group.ResiduallyFinite (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) := by
  have : Group.IsLERF (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) :=
    isLERF_segmentMaps_of_finite f g hf hg
  infer_instance

end VirtuallyFree

/-! ### Part 3: Essential infiniteness (`f.range ≠ ⊤`, `g.range ≠ ⊤`) -/

section EssentialInfinite

private noncomputable def alternatingNormalWord {ι : Type*} {C : Type x} {G : ι → Type w}
    [Group C] [∀ i, Group (G i)] {φ : ∀ i : ι, C →* G i}
    (d : NormalWord.Transversal φ) {i₀ i₁ : ι} (hi : i₀ ≠ i₁)
    {a : G i₀} (ha : a ∉ (φ i₀).range)
    {b : G i₁} (hb : b ∉ (φ i₁).range) :
    ∀ n : ℕ, { w : NormalWord d // w.toList.length = 2 * n ∧ w.fstIdx ≠ some i₁ }
  | 0 => ⟨NormalWord.empty, by simp, by simp [CoprodI.Word.fstIdx]⟩
  | n + 1 =>
    let ⟨wn, hlen, hfst⟩ := alternatingNormalWord d hi ha hb n
    let u := NormalWord.cons b wn hfst hb
    have hu_fst : u.fstIdx ≠ some i₀ := by
      simp [u, NormalWord.cons, CoprodI.Word.fstIdx_cons, hi.symm]
    let v := NormalWord.cons a u hu_fst ha
    ⟨v, by simp [v, u, hlen, Nat.mul_add],
      by simp [v, NormalWord.cons, CoprodI.Word.fstIdx_cons, hi]⟩

/-- **Infiniteness of Proper Pushouts**: if `φ : ∀ i : ι, C →* G i` consists of injective
homomorphisms and there exist two distinct indices `i₀ ≠ i₁` whose factor embeddings have proper
ranges (`(φ i₀).range ≠ ⊤` and `(φ i₁).range ≠ ⊤`), then `Monoid.PushoutI φ` is infinite (without
any finiteness assumption on `C` or `G i`). -/
theorem infinite_of_range_ne_top {ι : Type*} {C : Type x} {G : ι → Type w}
    [Group C] [∀ i, Group (G i)] {φ : ∀ i : ι, C →* G i}
    (hφ : ∀ i, Function.Injective (φ i)) {i₀ i₁ : ι} (hi : i₀ ≠ i₁)
    (hi₀ : (φ i₀).range ≠ ⊤) (hi₁ : (φ i₁).range ≠ ⊤) :
    Infinite (Monoid.PushoutI φ) := by
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hφ
  obtain ⟨a, ha⟩ : ∃ a : G i₀, a ∉ (φ i₀).range := by
    by_contra! hall
    exact hi₀ (eq_top_iff.mpr fun a _ ↦ hall a)
  obtain ⟨b, hb⟩ : ∃ b : G i₁, b ∉ (φ i₁).range := by
    by_contra! hall
    exact hi₁ (eq_top_iff.mpr fun b _ ↦ hall b)
  refine Infinite.of_injective (fun n : ℕ ↦ (alternatingNormalWord d hi ha hb n).1.prod) ?_
  intro m n hmn
  have hw := NormalWord.prod_injective hmn
  have hlen : 2 * m = 2 * n := by
    rw [← (alternatingNormalWord d hi ha hb m).2.1,
      ← (alternatingNormalWord d hi ha hb n).2.1, hw]
  omega

/-- **Infiniteness of Proper Amalgamated Free Products**: if `f : C →* A` and `g : C →* B` are
injective with `f.range ≠ ⊤` and `g.range ≠ ⊤`, then `A ∗_C B` is infinite. -/
theorem infinite_segmentMaps_of_range_ne_top {C : Type x} {A B : Type w}
    [Group C] [Group A] [Group B]
    {f : C →* A} {g : C →* B} {hf : Function.Injective f} {hg : Function.Injective g}
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤) :
    Infinite (Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)) := by
  refine infinite_of_range_ne_top (segmentMaps_injective hf hg)
    (i₀ := (false : SerreGraph.segment.V)) (i₁ := (true : SerreGraph.segment.V))
    Bool.false_ne_true ?_ ?_
  · rw [GraphOfGroups.segmentMaps_false]
    exact hf_ne
  · rw [GraphOfGroups.segmentMaps_true]
    exact hg_ne

/-- For finite groups `A` and `B` amalgamated along proper embeddings (`f.range ≠ ⊤`,
`g.range ≠ ⊤`), `P = A ∗_C B` is infinite, finitely generated, `Group.IsLERF`, and residually
finite, and admits an infinite normal finite-index finitely generated free subgroup `J` with
nontrivial finite quotient `P ⧸ J`. -/
theorem infinite_and_residuallyFinite_of_finite {C : Type x} {A B : Type w}
    [Group C] [Group A] [Group B] [Finite A] [Finite B]
    (f : C →* A) (g : C →* B) (hf : Function.Injective f) (hg : Function.Injective g)
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤) :
    let P := Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)
    Infinite P ∧ Group.FG P ∧ Group.IsLERF P ∧ Group.ResiduallyFinite P ∧
      ∃ J : Subgroup P, J.Normal ∧ J.FiniteIndex ∧ Infinite J ∧ Nontrivial (P ⧸ J) ∧
        IsFreeGroup J ∧ Group.FG J := by
  intro P
  have hinf : Infinite P := infinite_segmentMaps_of_range_ne_top hf_ne hg_ne
  have hFG : Group.FG P := fg_segmentMaps_of_finite f g hf hg
  have hLERF : Group.IsLERF P := isLERF_segmentMaps_of_finite f g hf hg
  have hRF : Group.ResiduallyFinite P := residuallyFinite_segmentMaps_of_finite f g hf hg
  obtain ⟨J, hnorm, hfi, hfree, hJFG, hbotL, _⟩ :=
    exists_normal_finiteIndex_free_subgroup_of_finite f g hf hg
  have hJinf : Infinite J := by
    rw [← not_finite_iff_infinite]
    intro hJfin
    have hPfin : Finite P := (Subgroup.finite_iff_finite_and_finiteIndex J).mpr ⟨hJfin, hfi⟩
    exact not_finite P
  have hquot : Nontrivial (P ⧸ J) := by
    obtain ⟨a, ha⟩ : ∃ a : A, a ∉ f.range := by
      by_contra! hall
      exact hf_ne (eq_top_iff.mpr fun a _ ↦ hall a)
    have ha1 : a ≠ 1 := fun h1 ↦ ha (h1 ▸ f.range.one_mem)
    let ιL : A →* P := Monoid.PushoutI.of
      (φ := GraphOfGroups.segmentMaps f g hf hg) (false : SerreGraph.segment.V)
    have hxJ : ιL a ∉ J := by
      intro hx
      have hmem : ιL a ∈ (⊥ : Subgroup P) := hbotL ▸ Subgroup.mem_inf.mpr ⟨hx, a, rfl⟩
      have heq : ιL a = ιL 1 := by simpa only [Subgroup.mem_bot, map_one] using hmem
      exact ha1 (Monoid.PushoutI.of_injective (segmentMaps_injective hf hg)
        (false : SerreGraph.segment.V) heq)
    refine ⟨QuotientGroup.mk (ιL a), 1, fun heq ↦ hxJ ?_⟩
    rwa [← QuotientGroup.eq_one_iff]
  exact ⟨hinf, hFG, hLERF, hRF, J, hnorm, hfi, hJinf, hquot, hfree, hJFG⟩

end EssentialInfinite

end Monoid.PushoutI

/-! ### Part 4: Transfers to universal pushout squares (`Group.IsPushoutSquare`) -/

namespace Group

open TauCeti

section PushoutSquareTransfer

private def uliftHom {G₀ : Type u₀} {G₁ : Type u₁} [Group G₀] [Group G₁] (f : G₀ →* G₁) :
    ULift.{max u₁ w} G₀ →* ULift.{max u₀ w} G₁ :=
  (MulEquiv.ulift : ULift.{max u₀ w} G₁ ≃* G₁).symm.toMonoidHom.comp
    (f.comp (MulEquiv.ulift : ULift.{max u₁ w} G₀ ≃* G₀).toMonoidHom)

private theorem uliftHom_injective {G₀ : Type u₀} {G₁ : Type u₁} [Group G₀] [Group G₁]
    {f : G₀ →* G₁} (hf : Function.Injective f) :
    Function.Injective (uliftHom.{u₀, u₁, w} f) :=
  (MulEquiv.ulift : ULift.{max u₀ w} G₁ ≃* G₁).symm.injective.comp
    (hf.comp (MulEquiv.ulift : ULift.{max u₁ w} G₀ ≃* G₀).injective)

private noncomputable def pushoutIMulEquivUlift
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂) :
    Monoid.PushoutI (GraphOfGroups.segmentMaps
      (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
      (uliftHom_injective.{u₀, u₁, max u₂ u} hf)
      (uliftHom_injective.{u₀, u₂, max u₁ u} hg)) ≃* P :=
  let e₀ : ULift.{max u₁ (max u₂ u)} G₀ ≃* G₀ := MulEquiv.ulift
  let e₁ : ULift.{max u₀ (max u₂ u)} G₁ ≃* G₁ := MulEquiv.ulift
  let e₂ : ULift.{max u₀ (max u₁ u)} G₂ ≃* G₂ := MulEquiv.ulift
  let eP : ULift.{max u₀ (max u₁ u₂)} P ≃* P := MulEquiv.ulift
  let f' := uliftHom.{u₀, u₁, max u₂ u} f
  let g' := uliftHom.{u₀, u₂, max u₁ u} g
  let hf' := uliftHom_injective.{u₀, u₁, max u₂ u} hf
  let hg' := uliftHom_injective.{u₀, u₂, max u₁ u} hg
  let φ' := GraphOfGroups.segmentMaps f' g' hf' hg'
  let ιL' : ULift.{max u₀ (max u₂ u)} G₁ →* Monoid.PushoutI φ' :=
    Monoid.PushoutI.of (φ := φ') (false : SerreGraph.segment.V)
  let ιR' : ULift.{max u₀ (max u₁ u)} G₂ →* Monoid.PushoutI φ' :=
    Monoid.PushoutI.of (φ := φ') (true : SerreGraph.segment.V)
  let Φ : Monoid.PushoutI φ' →* P :=
    Monoid.PushoutI.segmentLift f' g' hf' hg'
      (j₁.comp e₁.toMonoidHom) (j₂.comp e₂.toMonoidHom)
      (by
        ext ⟨c⟩
        exact hpush.isCommutingSquare.apply_eq c)
  let hcommΨ : f.IsCommutingSquare g
      (ιL'.comp e₁.symm.toMonoidHom) (ιR'.comp e₂.symm.toMonoidHom) :=
    (MonoidHom.isCommutingSquare_iff_forall f g _ _).mpr fun c ↦ by
      have hF : ιL' (f' (e₀.symm c)) = Monoid.PushoutI.base φ' (e₀.symm c) :=
        (congrArg (fun h : _ →* _ ↦ ιL' (h (e₀.symm c)))
          (GraphOfGroups.segmentMaps_false f' g' hf' hg')).symm.trans
          (Monoid.PushoutI.of_apply_eq_base φ' (false : SerreGraph.segment.V) (e₀.symm c))
      have hT : ιR' (g' (e₀.symm c)) = Monoid.PushoutI.base φ' (e₀.symm c) :=
        (congrArg (fun h : _ →* _ ↦ ιR' (h (e₀.symm c)))
          (GraphOfGroups.segmentMaps_true f' g' hf' hg')).symm.trans
          (Monoid.PushoutI.of_apply_eq_base φ' (true : SerreGraph.segment.V) (e₀.symm c))
      exact hF.trans hT.symm
  let Ψ : P →* Monoid.PushoutI φ' :=
    hpush.desc (ιL'.comp e₁.symm.toMonoidHom) (ιR'.comp e₂.symm.toMonoidHom) hcommΨ
  MonoidHom.toMulEquiv Φ Ψ
    (by
      have : Nonempty SerreGraph.segment.V := ⟨false⟩
      refine Monoid.PushoutI.hom_ext_nonempty fun v ↦ ?_
      cases v
      · refine DFunLike.ext _ _ fun a ↦ ?_
        have hΦ : Φ (ιL' a) = j₁ (e₁ a) :=
          Monoid.PushoutI.segmentLift_apply_false f' g' hf' hg'
            (j₁.comp e₁.toMonoidHom) (j₂.comp e₂.toMonoidHom) _ a
        have hΨ : Ψ (j₁ (e₁ a)) = ιL' (e₁.symm (e₁ a)) :=
          hpush.desc_apply_left _ _ hcommΨ (e₁ a)
        exact (congrArg Ψ hΦ).trans (hΨ.trans (congrArg ιL' (e₁.symm_apply_apply a)))
      · refine DFunLike.ext _ _ fun b ↦ ?_
        have hΦ : Φ (ιR' b) = j₂ (e₂ b) :=
          Monoid.PushoutI.segmentLift_apply_true f' g' hf' hg'
            (j₁.comp e₁.toMonoidHom) (j₂.comp e₂.toMonoidHom) _ b
        have hΨ : Ψ (j₂ (e₂ b)) = ιR' (e₂.symm (e₂ b)) :=
          hpush.desc_apply_right _ _ hcommΨ (e₂ b)
        exact (congrArg Ψ hΦ).trans (hΨ.trans (congrArg ιR' (e₂.symm_apply_apply b))))
    (by
      have hlifted :
          eP.symm.toMonoidHom.comp (Φ.comp Ψ) = eP.symm.toMonoidHom := by
        refine hpush.hom_ext_target ?_ ?_
        · ext a
          have hΨ : Ψ (j₁ a) = ιL' (e₁.symm a) := hpush.desc_apply_left _ _ hcommΨ a
          have hΦ : Φ (ιL' (e₁.symm a)) = j₁ a :=
            (Monoid.PushoutI.segmentLift_apply_false f' g' hf' hg'
              (j₁.comp e₁.toMonoidHom) (j₂.comp e₂.toMonoidHom) _ (e₁.symm a)).trans
              (congrArg j₁ (e₁.apply_symm_apply a))
          exact (congrArg Φ hΨ).trans hΦ
        · ext b
          have hΨ : Ψ (j₂ b) = ιR' (e₂.symm b) := hpush.desc_apply_right _ _ hcommΨ b
          have hΦ : Φ (ιR' (e₂.symm b)) = j₂ b :=
            (Monoid.PushoutI.segmentLift_apply_true f' g' hf' hg'
              (j₁.comp e₁.toMonoidHom) (j₂.comp e₂.toMonoidHom) _ (e₂.symm b)).trans
              (congrArg j₂ (e₂.apply_symm_apply b))
          exact (congrArg Φ hΨ).trans hΦ
      ext p
      exact eP.symm.injective (DFunLike.congr_fun hlifted p))

private theorem pushoutIMulEquivUlift_apply_left
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂)
    (a : ULift.{max u₀ (max u₂ u)} G₁) :
    pushoutIMulEquivUlift hf hg hpush
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps
        (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
        (uliftHom_injective.{u₀, u₁, max u₂ u} hf)
        (uliftHom_injective.{u₀, u₂, max u₁ u} hg))
        (false : SerreGraph.segment.V) a) =
      j₁ ((MulEquiv.ulift : ULift.{max u₀ (max u₂ u)} G₁ ≃* G₁) a) :=
  Monoid.PushoutI.segmentLift_apply_false
    (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
    (uliftHom_injective.{u₀, u₁, max u₂ u} hf)
    (uliftHom_injective.{u₀, u₂, max u₁ u} hg)
    (j₁.comp (MulEquiv.ulift : ULift.{max u₀ (max u₂ u)} G₁ ≃* G₁).toMonoidHom)
    (j₂.comp (MulEquiv.ulift : ULift.{max u₀ (max u₁ u)} G₂ ≃* G₂).toMonoidHom)
    (by ext ⟨c⟩; exact hpush.isCommutingSquare.apply_eq c) a

private theorem pushoutIMulEquivUlift_apply_right
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂)
    (b : ULift.{max u₀ (max u₁ u)} G₂) :
    pushoutIMulEquivUlift hf hg hpush
      (Monoid.PushoutI.of (φ := GraphOfGroups.segmentMaps
        (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
        (uliftHom_injective.{u₀, u₁, max u₂ u} hf)
        (uliftHom_injective.{u₀, u₂, max u₁ u} hg))
        (true : SerreGraph.segment.V) b) =
      j₂ ((MulEquiv.ulift : ULift.{max u₀ (max u₁ u)} G₂ ≃* G₂) b) :=
  Monoid.PushoutI.segmentLift_apply_true
    (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
    (uliftHom_injective.{u₀, u₁, max u₂ u} hf)
    (uliftHom_injective.{u₀, u₂, max u₁ u} hg)
    (j₁.comp (MulEquiv.ulift : ULift.{max u₀ (max u₂ u)} G₁ ≃* G₁).toMonoidHom)
    (j₂.comp (MulEquiv.ulift : ULift.{max u₀ (max u₁ u)} G₂ ≃* G₂).toMonoidHom)
    (by ext ⟨c⟩; exact hpush.isCommutingSquare.apply_eq c) b

/-- If `G₁` and `G₂` are finitely generated groups, the apex `P` of any universal pushout square
`(f, g, j₁, j₂)` is finitely generated. -/
theorem IsPushoutSquare.fg_of_fg {G₀ G₁ G₂ : Type*} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P] [Group.FG G₁] [Group.FG G₂]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hpush : IsPushoutSquare.{u} f g j₁ j₂) :
    Group.FG P := by
  have h1 : j₁.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective j₁.rangeRestrict_surjective)
  have h2 : j₂.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective j₂.rangeRestrict_surjective)
  rw [Group.fg_def, ← hpush.sup_range_eq_top]
  exact h1.sup h2

/-- Universal pushout transfer of `Monoid.PushoutI.exists_hom_perm_fin_injective_of_finite`: for
any universal pushout square of finite groups along injective span maps, there exist `m : ℕ` and
`ψ : P →* Equiv.Perm (Fin m)` injective on both `G₁` and `G₂`. -/
theorem IsPushoutSquare.exists_hom_perm_fin_injective_of_finite
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P] [Finite G₁] [Finite G₂]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂) :
    ∃ (m : ℕ) (ψ : P →* Equiv.Perm (Fin m)),
      Function.Injective (ψ.comp j₁) ∧ Function.Injective (ψ.comp j₂) := by
  let e₁ : ULift.{max u₀ (max u₂ u)} G₁ ≃* G₁ := MulEquiv.ulift
  let e₂ : ULift.{max u₀ (max u₁ u)} G₂ ≃* G₂ := MulEquiv.ulift
  let θ := pushoutIMulEquivUlift hf hg hpush
  let φ' := GraphOfGroups.segmentMaps
    (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
    (uliftHom_injective.{u₀, u₁, max u₂ u} hf) (uliftHom_injective.{u₀, u₂, max u₁ u} hg)
  obtain ⟨m, ψ₀, hL₀, hR₀⟩ :=
    Monoid.PushoutI.exists_hom_perm_fin_injective_of_finite
      (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
      (uliftHom_injective.{u₀, u₁, max u₂ u} hf) (uliftHom_injective.{u₀, u₂, max u₁ u} hg)
  have hθL : ∀ a : G₁, θ.symm (j₁ a) =
      Monoid.PushoutI.of (φ := φ') (false : SerreGraph.segment.V) (e₁.symm a) :=
    fun a ↦ θ.injective <| (θ.apply_symm_apply _).trans <|
      ((pushoutIMulEquivUlift_apply_left hf hg hpush (e₁.symm a)).trans
        (congrArg j₁ (e₁.apply_symm_apply a))).symm
  have hθR : ∀ b : G₂, θ.symm (j₂ b) =
      Monoid.PushoutI.of (φ := φ') (true : SerreGraph.segment.V) (e₂.symm b) :=
    fun b ↦ θ.injective <| (θ.apply_symm_apply _).trans <|
      ((pushoutIMulEquivUlift_apply_right hf hg hpush (e₂.symm b)).trans
        (congrArg j₂ (e₂.apply_symm_apply b))).symm
  refine ⟨m, ψ₀.comp θ.symm.toMonoidHom, fun a₁ a₂ h ↦ ?_, fun b₁ b₂ h ↦ ?_⟩
  · exact e₁.symm.injective <|
      hL₀ ((congrArg ψ₀ (hθL a₁)).symm.trans (h.trans (congrArg ψ₀ (hθL a₂))))
  · exact e₂.symm.injective <|
      hR₀ ((congrArg ψ₀ (hθR b₁)).symm.trans (h.trans (congrArg ψ₀ (hθR b₂))))

/-- **Universal Pushout Finite Amalgam Theorem**: if `(f, g, j₁, j₂)` is a universal pushout
square of groups with `G₁` and `G₂` finite and `f`, `g` injective, then `P` admits a normal
finite-index finitely generated free subgroup `J` satisfying `J ⊓ j₁.range = ⊥` and
`J ⊓ j₂.range = ⊥`. -/
theorem IsPushoutSquare.exists_normal_finiteIndex_free_subgroup_of_finite
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P] [Finite G₁] [Finite G₂]
    (f : G₀ →* G₁) (g : G₀ →* G₂) (j₁ : G₁ →* P) (j₂ : G₂ →* P)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂) :
    ∃ J : Subgroup P, J.Normal ∧ J.FiniteIndex ∧ IsFreeGroup J ∧ Group.FG J ∧
      J ⊓ j₁.range = ⊥ ∧ J ⊓ j₂.range = ⊥ := by
  let e₁ : ULift.{max u₀ (max u₂ u)} G₁ ≃* G₁ := MulEquiv.ulift
  let e₂ : ULift.{max u₀ (max u₁ u)} G₂ ≃* G₂ := MulEquiv.ulift
  let θ := pushoutIMulEquivUlift hf hg hpush
  let φ' := GraphOfGroups.segmentMaps
    (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
    (uliftHom_injective.{u₀, u₁, max u₂ u} hf) (uliftHom_injective.{u₀, u₂, max u₁ u} hg)
  obtain ⟨J₀, hnorm₀, hfi₀, hfree₀, hFG₀, hbotL₀, hbotR₀⟩ :=
    Monoid.PushoutI.exists_normal_finiteIndex_free_subgroup_of_finite
      (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
      (uliftHom_injective.{u₀, u₁, max u₂ u} hf) (uliftHom_injective.{u₀, u₂, max u₁ u} hg)
  let J : Subgroup P := J₀.comap θ.symm.toMonoidHom
  have hJmap : J = J₀.map θ.toMonoidHom := (Subgroup.map_equiv_eq_comap_symm θ J₀).symm
  let eJ : J₀ ≃* J := (θ.subgroupMap J₀).trans (MulEquiv.subgroupCongr hJmap.symm)
  have hfree : IsFreeGroup J := ((IsFreeGroup.basis J₀).map eJ).isFreeGroup
  have hFG : Group.FG J := Group.fg_of_surjective (f := eJ.toMonoidHom) eJ.surjective
  have hbotL : J ⊓ j₁.range = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro p ⟨hpJ, a, rfl⟩
    rw [Subgroup.mem_bot]
    have ha : θ.symm (j₁ a) =
        Monoid.PushoutI.of (φ := φ') (false : SerreGraph.segment.V) (e₁.symm a) :=
      θ.injective <| (θ.apply_symm_apply _).trans <|
        ((pushoutIMulEquivUlift_apply_left hf hg hpush (e₁.symm a)).trans
          (congrArg j₁ (e₁.apply_symm_apply a))).symm
    have hmem : θ.symm (j₁ a) ∈ (⊥ : Subgroup (Monoid.PushoutI φ')) :=
      hbotL₀ ▸ Subgroup.mem_inf.mpr ⟨hpJ, e₁.symm a, ha.symm⟩
    exact θ.symm.injective ((Subgroup.mem_bot.mp hmem).trans (map_one θ.symm).symm)
  have hbotR : J ⊓ j₂.range = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro p ⟨hpJ, b, rfl⟩
    rw [Subgroup.mem_bot]
    have hb : θ.symm (j₂ b) =
        Monoid.PushoutI.of (φ := φ') (true : SerreGraph.segment.V) (e₂.symm b) :=
      θ.injective <| (θ.apply_symm_apply _).trans <|
        ((pushoutIMulEquivUlift_apply_right hf hg hpush (e₂.symm b)).trans
          (congrArg j₂ (e₂.apply_symm_apply b))).symm
    have hmem : θ.symm (j₂ b) ∈ (⊥ : Subgroup (Monoid.PushoutI φ')) :=
      hbotR₀ ▸ Subgroup.mem_inf.mpr ⟨hpJ, e₂.symm b, hb.symm⟩
    exact θ.symm.injective ((Subgroup.mem_bot.mp hmem).trans (map_one θ.symm).symm)
  exact ⟨J, inferInstance, inferInstance, hfree, hFG, hbotL, hbotR⟩

/-- Universal pushout transfer of subgroup separability (`Group.IsLERF`) for finite amalgams. -/
theorem IsPushoutSquare.isLERF_of_finite
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P] [Finite G₁] [Finite G₂]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂) :
    Group.IsLERF P := by
  obtain ⟨J, _, hfi, hfree, _, _, _⟩ :=
    hpush.exists_normal_finiteIndex_free_subgroup_of_finite f g j₁ j₂ hf hg
  exact Group.IsLERF.of_finiteIndex J

/-- Universal pushout transfer of residual finiteness for finite amalgams. -/
theorem IsPushoutSquare.residuallyFinite_of_finite
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P] [Finite G₁] [Finite G₂]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂) :
    Group.ResiduallyFinite P := by
  have : Group.IsLERF P := hpush.isLERF_of_finite hf hg
  infer_instance

/-- Universal pushout transfer of infiniteness for proper injective group spans (`f.range ≠ ⊤` and
`g.range ≠ ⊤`, without requiring `G₁` or `G₂` to be finite). -/
theorem IsPushoutSquare.infinite_of_range_ne_top
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P]
    {f : G₀ →* G₁} {g : G₀ →* G₂} {j₁ : G₁ →* P} {j₂ : G₂ →* P}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂) :
    Infinite P := by
  have hf'_ne : (uliftHom.{u₀, u₁, max u₂ u} f).range ≠ ⊤ := by
    obtain ⟨a, ha⟩ : ∃ a : G₁, a ∉ f.range := by
      by_contra! hall
      exact hf_ne (eq_top_iff.mpr fun a _ ↦ hall a)
    intro htop
    obtain ⟨c', hc'⟩ := MonoidHom.mem_range.mp (htop ▸ Subgroup.mem_top (ULift.up a))
    exact ha ⟨c'.down, congrArg ULift.down hc'⟩
  have hg'_ne : (uliftHom.{u₀, u₂, max u₁ u} g).range ≠ ⊤ := by
    obtain ⟨b, hb⟩ : ∃ b : G₂, b ∉ g.range := by
      by_contra! hall
      exact hg_ne (eq_top_iff.mpr fun b _ ↦ hall b)
    intro htop
    obtain ⟨c', hc'⟩ := MonoidHom.mem_range.mp (htop ▸ Subgroup.mem_top (ULift.up b))
    exact hb ⟨c'.down, congrArg ULift.down hc'⟩
  have := Monoid.PushoutI.infinite_segmentMaps_of_range_ne_top
    (hf := uliftHom_injective.{u₀, u₁, max u₂ u} hf)
    (hg := uliftHom_injective.{u₀, u₂, max u₁ u} hg) hf'_ne hg'_ne
  exact Infinite.of_injective (pushoutIMulEquivUlift hf hg hpush)
    (pushoutIMulEquivUlift hf hg hpush).injective

/-- Universal pushout transfer combining infiniteness, finite generation, subgroup separability,
and residual finiteness for proper amalgams of finite groups. -/
theorem IsPushoutSquare.infinite_and_residuallyFinite_of_finite
    {G₀ : Type u₀} {G₁ : Type u₁} {G₂ : Type u₂} {P : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group P] [Finite G₁] [Finite G₂]
    (f : G₀ →* G₁) (g : G₀ →* G₂) (j₁ : G₁ →* P) (j₂ : G₂ →* P)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤)
    (hpush : IsPushoutSquare.{max u₀ (max u₁ (max u₂ u))} f g j₁ j₂) :
    Infinite P ∧ Group.FG P ∧ Group.IsLERF P ∧ Group.ResiduallyFinite P := by
  have hFG : Group.FG P := by
    let θ := pushoutIMulEquivUlift hf hg hpush
    have : Group.FG _ := Monoid.PushoutI.fg_segmentMaps_of_finite
      (uliftHom.{u₀, u₁, max u₂ u} f) (uliftHom.{u₀, u₂, max u₁ u} g)
      (uliftHom_injective.{u₀, u₁, max u₂ u} hf)
      (uliftHom_injective.{u₀, u₂, max u₁ u} hg)
    exact Group.fg_of_surjective (f := θ.toMonoidHom) θ.surjective
  exact ⟨hpush.infinite_of_range_ne_top hf hg hf_ne hg_ne, hFG,
    hpush.isLERF_of_finite hf hg, hpush.residuallyFinite_of_finite hf hg⟩

end PushoutSquareTransfer

end Group

/-! ### Part 5: Concrete examples ($\mathbb{Z}/4\mathbb{Z} *_{\mathbb{Z}/2\mathbb{Z}}
\mathbb{Z}/6\mathbb{Z}$ and degenerate sharpness) -/

namespace Monoid.PushoutI

open TauCeti

private def zmodTwoToFourAddHom : ZMod 2 →+ ZMod 4 where
  toFun x := (2 : ZMod 4) * (x.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

private def zmodTwoToSixAddHom : ZMod 2 →+ ZMod 6 where
  toFun x := (3 : ZMod 6) * (x.val : ZMod 6)
  map_zero' := by decide
  map_add' := by decide

/-- Concrete example on the central modular amalgam
`Multiplicative (ZMod 4) ∗_{Multiplicative (ZMod 2)} Multiplicative (ZMod 6)` over a nontrivial
finite amalgamated subgroup: the amalgam is infinite, finitely generated, `Group.IsLERF`, and
residually finite, and contains an infinite normal finite-index finitely generated free subgroup. -/
theorem exists_nontrivial_finite_amalgam_zmod_four_six :
    ∃ (f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4))
      (g : Multiplicative (ZMod 2) →* Multiplicative (ZMod 6))
      (hf : Function.Injective f) (hg : Function.Injective g),
      Nontrivial (Multiplicative (ZMod 2)) ∧ f.range ≠ ⊤ ∧ g.range ≠ ⊤ ∧
      let P := Monoid.PushoutI (GraphOfGroups.segmentMaps f g hf hg)
      Infinite P ∧ Group.FG P ∧ Group.IsLERF P ∧ Group.ResiduallyFinite P ∧
        ∃ J : Subgroup P, J.Normal ∧ J.FiniteIndex ∧ Infinite J ∧ Nontrivial (P ⧸ J) ∧
          IsFreeGroup J ∧ Group.FG J := by
  let f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) :=
    AddMonoidHom.toMultiplicative zmodTwoToFourAddHom
  let g : Multiplicative (ZMod 2) →* Multiplicative (ZMod 6) :=
    AddMonoidHom.toMultiplicative zmodTwoToSixAddHom
  have hf_add : Function.Injective zmodTwoToFourAddHom := by decide
  have hg_add : Function.Injective zmodTwoToSixAddHom := by decide
  have hf : Function.Injective f := fun x y hxy ↦
    Multiplicative.toAdd.injective (hf_add (congrArg Multiplicative.toAdd hxy))
  have hg : Function.Injective g := fun x y hxy ↦
    Multiplicative.toAdd.injective (hg_add (congrArg Multiplicative.toAdd hxy))
  have hnt : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦
      zero_ne_one (congrArg Multiplicative.toAdd h : (0 : ZMod 2) = 1)⟩
  have hf_ne : f.range ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp
      (htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 4)))
    have hc' : zmodTwoToFourAddHom c.toAdd = 1 := congrArg Multiplicative.toAdd hc
    generalize c.toAdd = x at hc'
    revert x hc'
    decide
  have hg_ne : g.range ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp
      (htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 6)))
    have hc' : zmodTwoToSixAddHom c.toAdd = 1 := congrArg Multiplicative.toAdd hc
    generalize c.toAdd = x at hc'
    revert x hc'
    decide
  exact ⟨f, g, hf, hg, hnt, hf_ne, hg_ne,
    infinite_and_residuallyFinite_of_finite f g hf hg hf_ne hg_ne⟩

/-- Sharpness of `f.range ≠ ⊤` in `infinite_segmentMaps_of_range_ne_top`: when the left embedding
is `MonoidHom.id C` (`(MonoidHom.id C).range = ⊤`) and `B` is finite, the amalgamated product
`C ∗_C B` is finite. -/
theorem finite_segmentMaps_id_left {C B : Type w} [Group C] [Group B] [Finite B]
    (g : C →* B) (hg : Function.Injective g) :
    Finite (Monoid.PushoutI
      (GraphOfGroups.segmentMaps (MonoidHom.id C) g Function.injective_id hg)) := by
  let φ := GraphOfGroups.segmentMaps (MonoidHom.id C) g Function.injective_id hg
  let r : Monoid.PushoutI φ →* B :=
    segmentLift (MonoidHom.id C) g Function.injective_id hg g (MonoidHom.id B) rfl
  let ιR : B →* Monoid.PushoutI φ :=
    Monoid.PushoutI.of (φ := φ) (true : SerreGraph.segment.V)
  have hsurj : Function.Surjective ιR := by
    have : Nonempty SerreGraph.segment.V := ⟨false⟩
    have hid : ιR.comp r = MonoidHom.id _ := by
      refine Monoid.PushoutI.hom_ext_nonempty fun b ↦ ?_
      cases b
      · refine DFunLike.ext _ _ fun c ↦ ?_
        let c' : C := c
        have hr : r (Monoid.PushoutI.of (φ := φ) (false : SerreGraph.segment.V) c') = g c' :=
          segmentLift_apply_false (MonoidHom.id C) g Function.injective_id hg g (MonoidHom.id B)
            rfl c'
        have hT : ιR (g c') = Monoid.PushoutI.base φ c' :=
          (congrArg (fun h : C →* B ↦ ιR (h c'))
            (GraphOfGroups.segmentMaps_true (MonoidHom.id C) g
              Function.injective_id hg)).symm.trans
            (Monoid.PushoutI.of_apply_eq_base φ (true : SerreGraph.segment.V) c')
        have hF : Monoid.PushoutI.of (φ := φ) (false : SerreGraph.segment.V) c' =
            Monoid.PushoutI.base φ c' :=
          (congrArg (fun h : C →* C ↦
              Monoid.PushoutI.of (φ := φ) (false : SerreGraph.segment.V) (h c'))
            (GraphOfGroups.segmentMaps_false (MonoidHom.id C) g
              Function.injective_id hg)).symm.trans
            (Monoid.PushoutI.of_apply_eq_base φ (false : SerreGraph.segment.V) c')
        exact (congrArg ιR hr).trans (hT.trans hF.symm)
      · refine DFunLike.ext _ _ fun b ↦ ?_
        exact congrArg ιR
          (segmentLift_apply_true (MonoidHom.id C) g Function.injective_id hg g (MonoidHom.id B)
            rfl b)
    exact fun p ↦ ⟨r p, DFunLike.congr_fun hid p⟩
  exact Finite.of_surjective ιR hsurj

end Monoid.PushoutI
