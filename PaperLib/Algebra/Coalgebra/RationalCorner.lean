module

public import PaperLib.Algebra.Coalgebra.LeftCoideal
public import PaperLib.RingTheory.Artinian.Semiartinian.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Rational Submodules of Convolution-Dual Modules and Radford's Corner Coalgebra

This module develops two foundational constructions for modules over the convolution dual algebra
`TauCeti.ConvolutionDual R C` of a coalgebra `C`:

1. **Rational submodule (`Coalgebra.IsRationalElem`, `Coalgebra.ratSubmodule`)**: for any left
   `TauCeti.ConvolutionDual R C`-module `M`, the submodule `ratSubmodule R C M` of elements `m : M`
   whose `C*`-action is given by a finite sum `f • m = ∑ i, f(cᵢ) • mᵢ` (`cᵢ ∈ C`, `mᵢ ∈ M`). Over a
   field `K`, every cyclic submodule `span C* {m}` (`m ∈ ratSubmodule K C M`) is finite-dimensional
   over `K`, hence `ratSubmodule K C M` is semiartinian (`instIsSemiartinianRatSubmodule`). If
   `ratSubmodule K C C* = ⊤`, then both `C*` and `C` are finite-dimensional over `K`. Conversely,
   every element annihilated by the dual annihilator ideal `D^⊥` of a finite-dimensional
   subcoalgebra `D` is rational, so `ratSubmodule K C M = ⊤` whenever `C` is finite-dimensional.
2. **Radford's corner coalgebra (`Coalgebra.cornerProj`, `Coalgebra.CornerCoalgebra`)**: for an
   idempotent `e : TauCeti.ConvolutionDual R C` (`he : IsIdempotentElem e`), the commuting left and
   right comodule contractions define an idempotent projection `cornerProj e : C →ₗ[R] C` whose
   image `CornerCoalgebra he` carries a canonical `R`-coalgebra structure (with counit `e` and
   projected comultiplication `(p ⊗ p) ∘ Δ`) whose convolution dual is canonically isomorphic as an
   `R`-algebra to the Peirce corner ring `he.Corner` (`Coalgebra.cornerCoalgebraDualAlgEquiv`).

## Main declarations

- `Coalgebra.IsRationalElem`, `Coalgebra.isRationalElem_def`, `Coalgebra.ratSubmodule`,
  `Coalgebra.ratSubmodule_def`, `Coalgebra.mem_ratSubmodule_iff`,
  `Coalgebra.map_ratSubmodule_le`: rational elements, the rational submodule, and functoriality.
- `Coalgebra.finite_span_singleton_of_mem_ratSubmodule`,
  `Coalgebra.isSemiartinian_span_singleton_of_mem_ratSubmodule`,
  `Coalgebra.instIsSemiartinianRatSubmodule`,
  `Coalgebra.finite_convDual_of_ratSubmodule_eq_top`,
  `Coalgebra.finite_of_ratSubmodule_eq_top`,
  `Coalgebra.mem_ratSubmodule_of_annihilated_by_finiteDimensional_subcoalgebra`,
  `Coalgebra.ratSubmodule_eq_top_of_finite`: finite-dimensionality of rational cyclic submodules,
  semiartinianness of `ratSubmodule`, finiteness from rationality of `C*`, and rationality from
  annihilation by `D^⊥`.
- `Coalgebra.cornerProj`, `Coalgebra.cornerProj_def`, `Coalgebra.cornerProj_apply`,
  `Coalgebra.rightComodEndOfDual_comp_leftComodEndOfDual_comm`,
  `Coalgebra.cornerProj_comp_cornerProj`, `Coalgebra.eval_cornerProj`,
  `Coalgebra.map_cornerProj_comul_comp_cornerProj`: the corner projection and its idempotence,
  evaluation, and coproduct identities.
- `Coalgebra.CornerCoalgebra`, `Coalgebra.CornerCoalgebra.proj`, `Coalgebra.CornerCoalgebra.incl`,
  `Coalgebra.CornerCoalgebra.instCoalgebra`, `Coalgebra.cornerCoalgebraDualAlgEquiv`: Radford's
  corner coalgebra `e ⇀ C ↼ e` and the canonical algebra isomorphism `(e ⇀ C ↼ e)* ≃ₐ[R] e C* e`.
- Witnesses: `Coalgebra.ratSubmodule_rat_eq_top`,
  `Coalgebra.one_notMem_ratSubmodule_finsupp_nat_rat`,
  `Coalgebra.cornerCoalgebra_one_rat_nontrivial`,
  `Coalgebra.cornerCoalgebra_zero_rat_subsingleton`.
-/

public section

open scoped TensorProduct

namespace Coalgebra

universe u v w x

/-! ### 1. Rational elements and the rational submodule `Coalgebra.ratSubmodule` -/

section RationalSubmoduleSemiring

variable (R : Type u) (C : Type v) {M : Type w} {N : Type x}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module (TauCeti.ConvolutionDual R C) M]
variable [AddCommMonoid N] [Module (TauCeti.ConvolutionDual R C) N]

/-- An element `m : M` of a left `TauCeti.ConvolutionDual R C`-module is **rational** if there is a
finite list `s` of pairs `(cᵢ, mᵢ) ∈ C × M` such that
`f • m = ∑ (cᵢ, mᵢ) ∈ s, algebraMap R C* (f cᵢ) • mᵢ` for every `f : C*`. -/
def IsRationalElem (m : M) : Prop :=
  ∃ s : List (C × M), ∀ f : TauCeti.ConvolutionDual R C,
    f • m = (s.map fun p ↦ algebraMap R (TauCeti.ConvolutionDual R C) (f.ofConv p.1) • p.2).sum

/-- Definitional characterization of `Coalgebra.IsRationalElem`. -/
theorem isRationalElem_def (m : M) :
    IsRationalElem R C m ↔
      ∃ s : List (C × M), ∀ f : TauCeti.ConvolutionDual R C,
        f • m =
          (s.map fun p ↦ algebraMap R (TauCeti.ConvolutionDual R C) (f.ofConv p.1) • p.2).sum :=
  Iff.rfl

variable (M) in
/-- The **rational submodule** `Coalgebra.ratSubmodule R C M` of a left
`TauCeti.ConvolutionDual R C`-module `M`, consisting of all rational elements of `M`. -/
def ratSubmodule : Submodule (TauCeti.ConvolutionDual R C) M where
  carrier := {m | IsRationalElem R C m}
  zero_mem' := ⟨[], fun _ ↦ by simp⟩
  add_mem' := by
    rintro m₁ m₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨s₁ ++ s₂, fun f ↦ ?_⟩
    rw [smul_add, hs₁ f, hs₂ f, List.map_append, List.sum_append]
  smul_mem' g m := by
    rintro ⟨s, hs⟩
    refine ⟨s.map fun p ↦ (leftComodEndOfDual g p.1, p.2), fun f ↦ ?_⟩
    rw [smul_smul, hs (f * g), List.map_map]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply, mul_apply_eq_eval_leftComodEndOfDual]

variable (M) in
/-- Definitional carrier of `Coalgebra.ratSubmodule`. -/
theorem ratSubmodule_def : (ratSubmodule R C M : Set M) = {m | IsRationalElem R C m} := (rfl)

@[simp, grind =]
theorem mem_ratSubmodule_iff {m : M} : m ∈ ratSubmodule R C M ↔ IsRationalElem R C m := Iff.rfl

/-- Every `TauCeti.ConvolutionDual R C`-linear map preserves the rational submodule. -/
theorem map_ratSubmodule_le (φ : M →ₗ[TauCeti.ConvolutionDual R C] N) :
    (ratSubmodule R C M).map φ ≤ ratSubmodule R C N := by
  rintro _ ⟨m, ⟨s, hs⟩, rfl⟩
  refine ⟨s.map fun p ↦ (p.1, φ p.2), fun f ↦ ?_⟩
  rw [← map_smul φ, hs f, map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [Function.comp_apply, map_smul]

end RationalSubmoduleSemiring

section RationalSubmoduleField

variable {K : Type u} {C : Type v} {M : Type w}
variable [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
variable [AddCommGroup M] [Module (TauCeti.ConvolutionDual K C) M]

/-- For a rational element `m ∈ ratSubmodule K C M` of a `C*`-module equipped with a compatible
`K`-vector-space structure, the cyclic `C*`-submodule `span C* {m}` is finite-dimensional over `K`.
-/
theorem finite_span_singleton_of_mem_ratSubmodule [Module K M]
    [IsScalarTower K (TauCeti.ConvolutionDual K C) M]
    {m : M} (hm : m ∈ ratSubmodule K C M) :
    Module.Finite K (Submodule.span (TauCeti.ConvolutionDual K C) ({m} : Set M)) := by
  classical
  obtain ⟨s, hs⟩ := hm
  let T : Submodule K M := Submodule.span K ((s.map Prod.snd).toFinset : Set M)
  have hTfin : Module.Finite K T := Module.Finite.span_of_finite K (Finset.finite_toSet _)
  have hle : ∀ y ∈ Submodule.span (TauCeti.ConvolutionDual K C) ({m} : Set M), y ∈ T := by
    intro y hy
    obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [hs f]
    refine T.list_sum_mem fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [algebraMap_smul]
    exact T.smul_mem _
      (Submodule.subset_span (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  let ι : Submodule.span (TauCeti.ConvolutionDual K C) ({m} : Set M) →ₗ[K] T :=
    { toFun := fun y ↦ ⟨y.1, hle y.1 y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (fun z : T ↦ z.1) h)
  exact FiniteDimensional.of_injective ι hinj

/-- Every cyclic `C*`-submodule generated by an element of `ratSubmodule K C M` is semiartinian. -/
theorem isSemiartinian_span_singleton_of_mem_ratSubmodule {m : M} (hm : m ∈ ratSubmodule K C M) :
    PaperLib.Module.IsSemiartinian (TauCeti.ConvolutionDual K C)
      (Submodule.span (TauCeti.ConvolutionDual K C) ({m} : Set M)) := by
  let _ : Module K M := Module.compHom M (algebraMap K (TauCeti.ConvolutionDual K C))
  let _ : IsScalarTower K (TauCeti.ConvolutionDual K C) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite K (Submodule.span (TauCeti.ConvolutionDual K C) ({m} : Set M)) :=
    finite_span_singleton_of_mem_ratSubmodule hm
  exact PaperLib.Module.IsSemiartinian.of_finite_over_field (K := K)

/-- The rational submodule `ratSubmodule K C M` is semiartinian as a left
`TauCeti.ConvolutionDual K C`-module. -/
instance instIsSemiartinianRatSubmodule :
    PaperLib.Module.IsSemiartinian (TauCeti.ConvolutionDual K C) (ratSubmodule K C M) := by
  have hsup : ratSubmodule K C M =
      ⨆ m : ratSubmodule K C M, Submodule.span (TauCeti.ConvolutionDual K C) {(m : M)} := by
    refine le_antisymm ?_ (iSup_le fun m ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr m.2)
    intro x hx
    exact Submodule.mem_iSup_of_mem ⟨x, hx⟩ (Submodule.mem_span_singleton_self x)
  have : PaperLib.Module.IsSemiartinian (TauCeti.ConvolutionDual K C)
      ↥(⨆ m : ratSubmodule K C M, Submodule.span (TauCeti.ConvolutionDual K C) {(m : M)}) :=
    PaperLib.Module.isSemiartinian_iSup _ fun m ↦
      isSemiartinian_span_singleton_of_mem_ratSubmodule m.2
  exact PaperLib.Module.IsSemiartinian.of_linearEquiv (LinearEquiv.ofEq _ _ hsup.symm)

/-- If the regular left module `C*` is rational (`ratSubmodule K C C* = ⊤`), then `C*` is
finite-dimensional over `K`. -/
theorem finite_convDual_of_ratSubmodule_eq_top
    (h : ratSubmodule K C (TauCeti.ConvolutionDual K C) = ⊤) :
    Module.Finite K (TauCeti.ConvolutionDual K C) := by
  have h1 : (1 : TauCeti.ConvolutionDual K C) ∈
      ratSubmodule K C (TauCeti.ConvolutionDual K C) := by
    rw [h]; exact Submodule.mem_top
  have : Module.Finite K
      (Submodule.span (TauCeti.ConvolutionDual K C)
        ({(1 : TauCeti.ConvolutionDual K C)} : Set _)) :=
    finite_span_singleton_of_mem_ratSubmodule h1
  have htop : Submodule.span (TauCeti.ConvolutionDual K C)
      ({(1 : TauCeti.ConvolutionDual K C)} : Set _) = ⊤ :=
    top_unique fun f _ ↦ Submodule.mem_span_singleton.mpr ⟨f, mul_one f⟩
  exact Module.Finite.equiv
    (((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).restrictScalars K)

/-- If the regular left module `C*` is rational (`ratSubmodule K C C* = ⊤`), then the coalgebra `C`
is finite-dimensional over `K`. -/
theorem finite_of_ratSubmodule_eq_top
    (h : ratSubmodule K C (TauCeti.ConvolutionDual K C) = ⊤) :
    Module.Finite K C := by
  have : Module.Finite K (TauCeti.ConvolutionDual K C) :=
    finite_convDual_of_ratSubmodule_eq_top h
  have : Module.Finite K (Module.Dual K C) :=
    Module.Finite.equiv (WithConv.linearEquiv K (Module.Dual K C))
  have : Module.Finite K (Module.Dual K (Module.Dual K C)) :=
    Subspace.instModuleDualFiniteDimensional
  have hinj : Function.Injective (Module.Dual.eval K C) :=
    LinearMap.ker_eq_bot.mp (Module.eval_ker (K := K) (V := C))
  exact FiniteDimensional.of_injective (Module.Dual.eval K C) hinj

/-- Any element `m : M` annihilated by the dual annihilator ideal `D.convAnnihilatorIdeal` of a
finite-dimensional subcoalgebra `D` of `C` is rational (`m ∈ ratSubmodule K C M`). -/
theorem mem_ratSubmodule_of_annihilated_by_finiteDimensional_subcoalgebra
    (D : TauCeti.Subcoalgebra K C) [Module.Finite K D] {m : M}
    (h : ∀ f ∈ D.convAnnihilatorIdeal, f • m = 0) :
    m ∈ ratSubmodule K C M := by
  classical
  let b := Module.finBasis K D
  have he : ∀ i : Fin (Module.finrank K D),
      ∃ e : TauCeti.ConvolutionDual K C,
        D.dualRestrictAlgHom e = WithConv.toConv (b.dualBasis i) :=
    fun i ↦ D.dualRestrictAlgHom_surjective (WithConv.toConv (b.dualBasis i))
  choose e he using he
  have heb : ∀ i j : Fin (Module.finrank K D),
      (e i).ofConv (b j : C) = if i = j then 1 else 0 := fun i j ↦ by
    have hij := LinearMap.congr_fun (congrArg WithConv.ofConv (he i)) (b j)
    rw [D.dualRestrictAlgHom_apply, WithConv.ofConv_toConv] at hij
    simpa [Module.Basis.dualBasis_apply_self, Finsupp.single_apply, eq_comm] using hij
  refine ⟨(List.finRange (Module.finrank K D)).map fun i ↦ ((b i : C), e i • m), fun f ↦ ?_⟩
  let g : TauCeti.ConvolutionDual K C :=
    f - ∑ i : Fin (Module.finrank K D),
      algebraMap K (TauCeti.ConvolutionDual K C) (f.ofConv (b i : C)) * e i
  have hg : g ∈ D.convAnnihilatorIdeal := by
    rw [D.mem_convAnnihilatorIdeal]
    intro c hc
    let ψ : Module.Dual K D := g.ofConv ∘ₗ (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
    have hψ0 : ψ = 0 := b.ext fun j ↦ by
      simp only [ψ, g, LinearMap.comp_apply, WithConv.ofConv_sub, LinearMap.sub_apply,
        WithConv.ofConv_sum, LinearMap.sum_apply, LinearMap.zero_apply]
      have hterm : ∀ i : Fin (Module.finrank K D),
          (algebraMap K (TauCeti.ConvolutionDual K C) (f.ofConv (b i : C)) * e i).ofConv (b j : C) =
            if i = j then f.ofConv (b i : C) else 0 := fun i ↦ by
        rw [← Algebra.smul_def, WithConv.ofConv_smul, LinearMap.smul_apply, heb i j]
        split_ifs <;> simp
      simp [hterm]
    have hc0 := LinearMap.congr_fun hψ0 ⟨c, hc⟩
    simpa [ψ] using hc0
  have hgm : g • m = 0 := h g hg
  have hfm : f • m =
      ∑ i : Fin (Module.finrank K D),
        algebraMap K (TauCeti.ConvolutionDual K C) (f.ofConv (b i : C)) • (e i • m) := by
    have hsub : f • m - (∑ i : Fin (Module.finrank K D),
        algebraMap K (TauCeti.ConvolutionDual K C) (f.ofConv (b i : C)) * e i) • m = 0 := by
      simpa only [g, sub_smul] using hgm
    rw [sub_eq_zero.mp hsub, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
  rw [hfm, List.map_map, Fin.sum_univ_def]
  rfl

variable (K C M) in
/-- If the coalgebra `C` is finite-dimensional over `K`, then every left
`TauCeti.ConvolutionDual K C`-module `M` is rational (`ratSubmodule K C M = ⊤`). -/
theorem ratSubmodule_eq_top_of_finite [Module.Finite K C] : ratSubmodule K C M = ⊤ := by
  refine top_unique fun m _ ↦ ?_
  have : Module.Finite K (⊤ : TauCeti.Subcoalgebra K C) :=
    Module.Finite.equiv
      (((PaperLib.Subcoalgebra.toSubmoduleLinearEquiv
          (⊤ : TauCeti.Subcoalgebra K C)).symm.trans
        (LinearEquiv.ofEq _ _ TauCeti.Subcoalgebra.top_toSubmodule)).trans
        Submodule.topEquiv).symm
  refine mem_ratSubmodule_of_annihilated_by_finiteDimensional_subcoalgebra
    (⊤ : TauCeti.Subcoalgebra K C) fun f hf ↦ ?_
  have hf0 : f = 0 := WithConv.ext <| LinearMap.ext fun c ↦
    (TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal.mp hf) c (TauCeti.Subcoalgebra.mem_top c)
  rw [hf0, zero_smul]

end RationalSubmoduleField

/-! ### 2. Radford's corner coalgebra `Coalgebra.CornerCoalgebra` -/

section CornerProj

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The right-side and left-side convolution endomorphisms `rightComodEndOfDual f` and
`leftComodEndOfDual g` commute on `C`. -/
theorem rightComodEndOfDual_comp_leftComodEndOfDual_comm_of_pair
    (f g : TauCeti.ConvolutionDual R C) :
    (rightComodEndOfDual f).toLinearMap ∘ₗ (leftComodEndOfDual g).toLinearMap =
      (leftComodEndOfDual g).toLinearMap ∘ₗ (rightComodEndOfDual f).toLinearMap :=
  LinearMap.ext fun c ↦ by
    simp only [LinearMap.comp_apply, leftComodEndOfDual_def]
    exact TauCeti.Comodule.Hom.map_convolutionAction (rightComodEndOfDual f) g c

/-- For any `e : TauCeti.ConvolutionDual R C`, `rightComodEndOfDual e` and `leftComodEndOfDual e`
commute as `R`-linear endomorphisms of `C`. -/
theorem rightComodEndOfDual_comp_leftComodEndOfDual_comm (e : TauCeti.ConvolutionDual R C) :
    (rightComodEndOfDual e).toLinearMap ∘ₗ (leftComodEndOfDual e).toLinearMap =
      (leftComodEndOfDual e).toLinearMap ∘ₗ (rightComodEndOfDual e).toLinearMap :=
  rightComodEndOfDual_comp_leftComodEndOfDual_comm_of_pair e e

/-- The two-sided corner contraction `cornerProj e : C →ₗ[R] C`, given by
`c ↦ e ⇀ c ↼ e = rightComodEndOfDual e (leftComodEndOfDual e c)`. -/
noncomputable def cornerProj (e : TauCeti.ConvolutionDual R C) : C →ₗ[R] C :=
  (rightComodEndOfDual e).toLinearMap ∘ₗ (leftComodEndOfDual e).toLinearMap

/-- Definitional formula for `Coalgebra.cornerProj`. -/
theorem cornerProj_def (e : TauCeti.ConvolutionDual R C) :
    cornerProj e = (rightComodEndOfDual e).toLinearMap ∘ₗ (leftComodEndOfDual e).toLinearMap :=
  (rfl)

@[simp, grind =]
theorem cornerProj_apply (e : TauCeti.ConvolutionDual R C) (c : C) :
    cornerProj e c = rightComodEndOfDual e (leftComodEndOfDual e c) := (rfl)

/-- Evaluating any functional `f : C*` on `cornerProj e c` equals `(e * f * e)(c)`. -/
@[grind =]
theorem eval_cornerProj {e : TauCeti.ConvolutionDual R C}
    (f : TauCeti.ConvolutionDual R C) (c : C) :
    f.ofConv (cornerProj e c) = (e * f * e).ofConv c := by
  rw [cornerProj_apply, ← mul_apply_eq_eval_rightComodEndOfDual,
    ← mul_apply_eq_eval_leftComodEndOfDual]

private lemma leftComodEndOfDual_comp_self {e : TauCeti.ConvolutionDual R C}
    (he : IsIdempotentElem e) :
    (leftComodEndOfDual e).toLinearMap ∘ₗ (leftComodEndOfDual e).toLinearMap =
      (leftComodEndOfDual e).toLinearMap := by
  change (leftComodEndOfDual e * leftComodEndOfDual e).toLinearMap = _
  rw [← leftComodEndOfDual_mul, he.eq]

private lemma rightComodEndOfDual_comp_self {e : TauCeti.ConvolutionDual R C}
    (he : IsIdempotentElem e) :
    (rightComodEndOfDual e).toLinearMap ∘ₗ (rightComodEndOfDual e).toLinearMap =
      (rightComodEndOfDual e).toLinearMap := by
  change ((rightComodEndOfDual e).comp (rightComodEndOfDual e)).toLinearMap = _
  rw [← rightComodEndOfDual_mul, he.eq]

/-- For an idempotent `e : C*`, `cornerProj e` absorbs `leftComodEndOfDual e` on the right. -/
theorem cornerProj_comp_leftComodEndOfDual {e : TauCeti.ConvolutionDual R C}
    (he : IsIdempotentElem e) :
    cornerProj e ∘ₗ (leftComodEndOfDual e).toLinearMap = cornerProj e := by
  rw [cornerProj_def, LinearMap.comp_assoc, leftComodEndOfDual_comp_self he]

/-- For an idempotent `e : C*`, `cornerProj e` absorbs `rightComodEndOfDual e` on the right. -/
theorem cornerProj_comp_rightComodEndOfDual {e : TauCeti.ConvolutionDual R C}
    (he : IsIdempotentElem e) :
    cornerProj e ∘ₗ (rightComodEndOfDual e).toLinearMap = cornerProj e := by
  rw [cornerProj_def, LinearMap.comp_assoc, ← rightComodEndOfDual_comp_leftComodEndOfDual_comm,
    ← LinearMap.comp_assoc, rightComodEndOfDual_comp_self he]

/-- For an idempotent `e : C*`, `cornerProj e` is an idempotent linear endomorphism of `C`. -/
theorem cornerProj_comp_cornerProj {e : TauCeti.ConvolutionDual R C} (he : IsIdempotentElem e) :
    cornerProj e ∘ₗ cornerProj e = cornerProj e := by
  conv_lhs => rhs; rw [cornerProj_def]
  rw [← LinearMap.comp_assoc, cornerProj_comp_rightComodEndOfDual he,
    cornerProj_comp_leftComodEndOfDual he]

/-- Pointwise idempotence of `cornerProj e` for an idempotent `e : C*`. -/
theorem cornerProj_cornerProj {e : TauCeti.ConvolutionDual R C} (he : IsIdempotentElem e) (c : C) :
    cornerProj e (cornerProj e c) = cornerProj e c :=
  LinearMap.congr_fun (cornerProj_comp_cornerProj he) c

/-- Comultiplication of `cornerProj e`:
`Δ ∘ cornerProj e = (rightComodEndOfDual e ⊗ leftComodEndOfDual e) ∘ Δ`. -/
theorem comul_comp_cornerProj (e : TauCeti.ConvolutionDual R C) :
    Coalgebra.comul (R := R) (A := C) ∘ₗ cornerProj e =
      _root_.TensorProduct.map (rightComodEndOfDual e).toLinearMap
        (leftComodEndOfDual e).toLinearMap ∘ₗ Coalgebra.comul (R := R) (A := C) := by
  have hR : Coalgebra.comul (R := R) (A := C) ∘ₗ (rightComodEndOfDual e).toLinearMap =
      _root_.TensorProduct.map (rightComodEndOfDual e).toLinearMap LinearMap.id ∘ₗ
        Coalgebra.comul (R := R) (A := C) :=
    ((rightComodEndOfDual e).map_coact).symm
  have hL : Coalgebra.comul (R := R) (A := C) ∘ₗ (leftComodEndOfDual e).toLinearMap =
      _root_.TensorProduct.map LinearMap.id (leftComodEndOfDual e).toLinearMap ∘ₗ
        Coalgebra.comul (R := R) (A := C) := by
    simpa only [LeftComodule.lcoact_self, LinearMap.lTensor_def] using
      ((leftComodEndOfDual e).map_lcoact').symm
  rw [cornerProj_def, ← LinearMap.comp_assoc, hR, LinearMap.comp_assoc, hL, ← LinearMap.comp_assoc,
    ← _root_.TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- Radford's coproduct invariance identity: for an idempotent `e : C*`,
`(cornerProj e ⊗ cornerProj e) ∘ Δ ∘ cornerProj e = (cornerProj e ⊗ cornerProj e) ∘ Δ`. -/
theorem map_cornerProj_comul_comp_cornerProj {e : TauCeti.ConvolutionDual R C}
    (he : IsIdempotentElem e) :
    _root_.TensorProduct.map (cornerProj e) (cornerProj e) ∘ₗ
        Coalgebra.comul (R := R) (A := C) ∘ₗ cornerProj e =
      _root_.TensorProduct.map (cornerProj e) (cornerProj e) ∘ₗ
        Coalgebra.comul (R := R) (A := C) := by
  rw [comul_comp_cornerProj, ← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp,
    cornerProj_comp_rightComodEndOfDual he, cornerProj_comp_leftComodEndOfDual he]

end CornerProj

/-- **Radford's corner coalgebra** `e ⇀ C ↼ e` associated to an idempotent
`e : TauCeti.ConvolutionDual R C`, realized as the fixed-point carrier of `cornerProj e`. -/
@[ext]
structure CornerCoalgebra {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] {e : TauCeti.ConvolutionDual R C} (he : IsIdempotentElem e) where
  /-- The underlying element of `C`. -/
  val : C
  /-- Fixed-point invariance under `cornerProj e`. -/
  property : cornerProj e val = val

namespace CornerCoalgebra

section SemiringStructure

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {e : TauCeti.ConvolutionDual R C} {he : IsIdempotentElem e}

/-- Zero element of `Coalgebra.CornerCoalgebra he`. -/
instance instZero : Zero (CornerCoalgebra he) := ⟨⟨0, map_zero _⟩⟩

/-- Addition on `Coalgebra.CornerCoalgebra he`. -/
instance instAdd : Add (CornerCoalgebra he) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [map_add, x.property, y.property]⟩⟩

/-- Scalar multiplication on `Coalgebra.CornerCoalgebra he`. -/
instance instSMul : SMul R (CornerCoalgebra he) :=
  ⟨fun r x ↦ ⟨r • x.val, by rw [map_smul, x.property]⟩⟩

@[simp, grind =] theorem val_zero : (0 : CornerCoalgebra he).val = 0 := (rfl)

@[simp, grind =] theorem val_add (x y : CornerCoalgebra he) : (x + y).val = x.val + y.val := (rfl)

@[simp, grind =] theorem val_smul (r : R) (x : CornerCoalgebra he) : (r • x).val = r • x.val :=
  (rfl)

/-- Coercion to the ambient coalgebra `C` is injective on `CornerCoalgebra he`. -/
theorem val_injective : Function.Injective (CornerCoalgebra.val : CornerCoalgebra he → C) :=
  fun _ _ ↦ CornerCoalgebra.ext

/-- `AddCommMonoid` instance on `Coalgebra.CornerCoalgebra he`. -/
instance instAddCommMonoid : AddCommMonoid (CornerCoalgebra he) where
  zero := 0
  add := (· + ·)
  nsmul := nsmulRec
  zero_add _ := CornerCoalgebra.ext (zero_add _)
  add_zero _ := CornerCoalgebra.ext (add_zero _)
  add_assoc _ _ _ := CornerCoalgebra.ext (add_assoc _ _ _)
  add_comm _ _ := CornerCoalgebra.ext (add_comm _ _)

/-- `Module R` instance on `Coalgebra.CornerCoalgebra he`. -/
instance instModule : Module R (CornerCoalgebra he) :=
  Function.Injective.module R
    { toFun := CornerCoalgebra.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    val_injective (fun _ _ ↦ rfl)

variable (he)

/-- Canonical `R`-linear inclusion `CornerCoalgebra he →ₗ[R] C`. -/
def incl : CornerCoalgebra he →ₗ[R] C where
  toFun := CornerCoalgebra.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-linear projection `C →ₗ[R] CornerCoalgebra he` onto the corner coalgebra. -/
noncomputable def proj : C →ₗ[R] CornerCoalgebra he where
  toFun c := ⟨cornerProj e c, cornerProj_cornerProj he c⟩
  map_add' _ _ := CornerCoalgebra.ext (map_add (cornerProj e) _ _)
  map_smul' _ _ := CornerCoalgebra.ext (map_smul (cornerProj e) _ _)

@[simp, grind =] theorem incl_apply (x : CornerCoalgebra he) : incl he x = x.val := (rfl)

@[simp, grind =] theorem val_proj (c : C) : (proj he c).val = cornerProj e c := (rfl)

@[simp]
theorem incl_comp_proj : incl he ∘ₗ proj he = cornerProj e :=
  LinearMap.ext fun _ ↦ rfl

@[simp]
theorem proj_comp_incl : proj he ∘ₗ incl he = LinearMap.id :=
  LinearMap.ext fun x ↦ CornerCoalgebra.ext x.property

theorem proj_incl (x : CornerCoalgebra he) : proj he (incl he x) = x :=
  CornerCoalgebra.ext x.property

@[simp]
theorem proj_val (x : CornerCoalgebra he) : proj he x.val = x :=
  CornerCoalgebra.ext x.property

@[simp]
theorem proj_comp_cornerProj : proj he ∘ₗ cornerProj e = proj he :=
  LinearMap.ext fun c ↦ CornerCoalgebra.ext (cornerProj_cornerProj he c)

@[simp]
theorem proj_comp_leftComodEndOfDual : proj he ∘ₗ (leftComodEndOfDual e).toLinearMap = proj he :=
  LinearMap.ext fun c ↦ CornerCoalgebra.ext
    (LinearMap.congr_fun (cornerProj_comp_leftComodEndOfDual he) c)

@[simp]
theorem proj_comp_rightComodEndOfDual : proj he ∘ₗ (rightComodEndOfDual e).toLinearMap = proj he :=
  LinearMap.ext fun c ↦ CornerCoalgebra.ext
    (LinearMap.congr_fun (cornerProj_comp_rightComodEndOfDual he) c)

/-- Projected coproduct invariance:
`(proj he ⊗ proj he) ∘ Δ ∘ cornerProj e = (proj he ⊗ proj he) ∘ Δ`. -/
theorem map_proj_comul_comp_cornerProj :
    _root_.TensorProduct.map (proj he) (proj he) ∘ₗ
        Coalgebra.comul (R := R) (A := C) ∘ₗ cornerProj e =
      _root_.TensorProduct.map (proj he) (proj he) ∘ₗ Coalgebra.comul (R := R) (A := C) := by
  calc
    _root_.TensorProduct.map (proj he) (proj he) ∘ₗ Coalgebra.comul (R := R) (A := C) ∘ₗ
        cornerProj e
      = _root_.TensorProduct.map (proj he ∘ₗ cornerProj e) (proj he ∘ₗ cornerProj e) ∘ₗ
          Coalgebra.comul (R := R) (A := C) ∘ₗ cornerProj e := by
        rw [proj_comp_cornerProj]
    _ = _root_.TensorProduct.map (proj he) (proj he) ∘ₗ
          (_root_.TensorProduct.map (cornerProj e) (cornerProj e) ∘ₗ
            Coalgebra.comul (R := R) (A := C) ∘ₗ cornerProj e) := by
        rw [_root_.TensorProduct.map_comp, LinearMap.comp_assoc]
    _ = _root_.TensorProduct.map (proj he) (proj he) ∘ₗ
          (_root_.TensorProduct.map (cornerProj e) (cornerProj e) ∘ₗ
            Coalgebra.comul (R := R) (A := C)) := by
        rw [map_cornerProj_comul_comp_cornerProj he]
    _ = _root_.TensorProduct.map (proj he) (proj he) ∘ₗ Coalgebra.comul (R := R) (A := C) := by
        rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp, proj_comp_cornerProj]

/-- `CoalgebraStruct R` on `Coalgebra.CornerCoalgebra he` with `counit x = e(x)` and
`comul x = (proj he ⊗ proj he) (Δ x)`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (CornerCoalgebra he) where
  comul := _root_.TensorProduct.map (proj he) (proj he) ∘ₗ
    Coalgebra.comul (R := R) (A := C) ∘ₗ incl he
  counit := e.ofConv ∘ₗ incl he

@[simp, grind =]
theorem comul_apply (x : CornerCoalgebra he) :
    Coalgebra.comul (R := R) x =
      _root_.TensorProduct.map (proj he) (proj he) (Coalgebra.comul (R := R) x.val) := (rfl)

@[simp, grind =]
theorem counit_apply (x : CornerCoalgebra he) :
    Coalgebra.counit (R := R) x = e.ofConv x.val := (rfl)

/-- **Radford's corner coalgebra structure** on `CornerCoalgebra he`: coassociative and counital
with counit `e` and projected comultiplication `(proj he ⊗ proj he) ∘ Δ`. -/
noncomputable instance instCoalgebra : Coalgebra R (CornerCoalgebra he) where
  coassoc := by
    let p := proj he
    let i := incl he
    let Δ := Coalgebra.comul (R := R) (A := C)
    change (_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).rTensor _ ∘ₗ
          (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i) =
      (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).lTensor _ ∘ₗ
        (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i)
    have hL : (_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).rTensor _ ∘ₗ
          (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i) =
      _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
        (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ ∘ₗ i := by
      have h1 : (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).rTensor _ ∘ₗ
            _root_.TensorProduct.map p p =
          _root_.TensorProduct.map (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ (i ∘ₗ p)) p := by
        rw [LinearMap.rTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
          LinearMap.comp_assoc, LinearMap.comp_assoc]
      have h2 : _root_.TensorProduct.map (_root_.TensorProduct.map p p ∘ₗ Δ) p =
          _root_.TensorProduct.map (_root_.TensorProduct.map p p) p ∘ₗ Δ.rTensor C := by
        rw [LinearMap.rTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.comp_id]
      have h3 : (_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
            _root_.TensorProduct.map (_root_.TensorProduct.map p p) p =
          _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
            (_root_.TensorProduct.assoc R C C C).toLinearMap :=
        (_root_.TensorProduct.map_map_comp_assoc_eq p p p).symm
      calc
        (_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
            (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).rTensor _ ∘ₗ
              (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i)
          = (_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
              ((_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).rTensor _ ∘ₗ
                _root_.TensorProduct.map p p) ∘ₗ Δ ∘ₗ i := by
            simp only [LinearMap.comp_assoc]
        _ = (_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
              _root_.TensorProduct.map (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ (i ∘ₗ p)) p ∘ₗ
                Δ ∘ₗ i := by rw [h1]
        _ = (_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
              _root_.TensorProduct.map (_root_.TensorProduct.map p p ∘ₗ Δ) p ∘ₗ Δ ∘ₗ i := by
            rw [incl_comp_proj he, map_proj_comul_comp_cornerProj he]
        _ = ((_root_.TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
              _root_.TensorProduct.map (_root_.TensorProduct.map p p) p) ∘ₗ
                Δ.rTensor C ∘ₗ Δ ∘ₗ i := by
            rw [h2]; simp only [LinearMap.comp_assoc]
        _ = _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
              (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ ∘ₗ i := by
            rw [h3]; simp only [LinearMap.comp_assoc]
    have hR : (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).lTensor _ ∘ₗ
          (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i) =
      _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
        Δ.lTensor C ∘ₗ Δ ∘ₗ i := by
      have h1 : (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).lTensor _ ∘ₗ
            _root_.TensorProduct.map p p =
          _root_.TensorProduct.map p (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ (i ∘ₗ p)) := by
        rw [LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
          LinearMap.comp_assoc, LinearMap.comp_assoc]
      have h2 : _root_.TensorProduct.map p (_root_.TensorProduct.map p p ∘ₗ Δ) =
          _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ Δ.lTensor C := by
        rw [LinearMap.lTensor_def, ← _root_.TensorProduct.map_comp, LinearMap.comp_id]
      calc
        (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).lTensor _ ∘ₗ
            (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i)
          = ((_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ i).lTensor _ ∘ₗ
              _root_.TensorProduct.map p p) ∘ₗ Δ ∘ₗ i := by
            simp only [LinearMap.comp_assoc]
        _ = _root_.TensorProduct.map p (_root_.TensorProduct.map p p ∘ₗ Δ ∘ₗ (i ∘ₗ p)) ∘ₗ
              Δ ∘ₗ i := by rw [h1]
        _ = _root_.TensorProduct.map p (_root_.TensorProduct.map p p ∘ₗ Δ) ∘ₗ Δ ∘ₗ i := by
            rw [incl_comp_proj he, map_proj_comul_comp_cornerProj he]
        _ = _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
              Δ.lTensor C ∘ₗ Δ ∘ₗ i := by
            rw [h2]; simp only [LinearMap.comp_assoc]
    rw [hL, hR]
    have hco : (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ =
        Δ.lTensor C ∘ₗ Δ := Coalgebra.coassoc (R := R) (A := C)
    calc
      _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
          (_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ ∘ₗ i
        = _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
            ((_root_.TensorProduct.assoc R C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ) ∘ₗ i := by
          simp only [LinearMap.comp_assoc]
      _ = _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ
            (Δ.lTensor C ∘ₗ Δ) ∘ₗ i := by rw [hco]
      _ = _root_.TensorProduct.map p (_root_.TensorProduct.map p p) ∘ₗ Δ.lTensor C ∘ₗ Δ ∘ₗ i := by
          simp only [LinearMap.comp_assoc]
  rTensor_counit_comp_comul := by
    ext x
    apply (_root_.TensorProduct.lid R (CornerCoalgebra he)).injective
    simp only [LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
      _root_.TensorProduct.lid_tmul, one_smul, comul_apply]
    have hmap : (_root_.TensorProduct.lid R (CornerCoalgebra he)).toLinearMap ∘ₗ
        (e.ofConv ∘ₗ incl he).rTensor (CornerCoalgebra he) ∘ₗ
          _root_.TensorProduct.map (proj he) (proj he) =
        proj he ∘ₗ (_root_.TensorProduct.lid R C).toLinearMap ∘ₗ e.ofConv.rTensor C := by
      refine _root_.TensorProduct.ext' fun c d ↦ ?_
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul, incl_apply, val_proj]
      rw [eval_cornerProj, he.eq, he.eq, map_smul]
    have h1 := LinearMap.congr_fun hmap (Coalgebra.comul (R := R) x.val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    change (_root_.TensorProduct.lid R (CornerCoalgebra he))
      (((e.ofConv ∘ₗ incl he).rTensor (CornerCoalgebra he))
        (_root_.TensorProduct.map (proj he) (proj he) (Coalgebra.comul (R := R) x.val))) = x
    rw [h1]
    have hright : _root_.TensorProduct.lid R C (e.ofConv.rTensor C (Coalgebra.comul x.val)) =
        rightComodEndOfDual e x.val := (rightComodEndOfDual_apply e x.val).symm
    rw [hright]
    have hproj : proj he (rightComodEndOfDual e x.val) = proj he x.val :=
      LinearMap.congr_fun (proj_comp_rightComodEndOfDual he) x.val
    rw [hproj, proj_val]
  lTensor_counit_comp_comul := by
    ext x
    apply (_root_.TensorProduct.rid R (CornerCoalgebra he)).injective
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply,
      _root_.TensorProduct.rid_tmul, one_smul, comul_apply]
    have hmap : (_root_.TensorProduct.rid R (CornerCoalgebra he)).toLinearMap ∘ₗ
        (e.ofConv ∘ₗ incl he).lTensor (CornerCoalgebra he) ∘ₗ
          _root_.TensorProduct.map (proj he) (proj he) =
        proj he ∘ₗ (_root_.TensorProduct.rid R C).toLinearMap ∘ₗ e.ofConv.lTensor C := by
      refine _root_.TensorProduct.ext' fun c d ↦ ?_
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, _root_.TensorProduct.rid_tmul, incl_apply, val_proj]
      rw [eval_cornerProj, he.eq, he.eq, map_smul]
    have h1 := LinearMap.congr_fun hmap (Coalgebra.comul (R := R) x.val)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    change (_root_.TensorProduct.rid R (CornerCoalgebra he))
      (((e.ofConv ∘ₗ incl he).lTensor (CornerCoalgebra he))
        (_root_.TensorProduct.map (proj he) (proj he) (Coalgebra.comul (R := R) x.val))) = x
    rw [h1]
    have hleft : _root_.TensorProduct.rid R C (e.ofConv.lTensor C (Coalgebra.comul x.val)) =
        leftComodEndOfDual e x.val := by
      rw [leftComodEndOfDual_apply, LinearMap.tensorComponent_def, LinearMap.comp_apply]
      rfl
    rw [hleft]
    have hproj : proj he (leftComodEndOfDual e x.val) = proj he x.val :=
      LinearMap.congr_fun (proj_comp_leftComodEndOfDual he) x.val
    rw [hproj, proj_val]

end SemiringStructure

section GroupStructure

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommGroup C] [Module R C] [Coalgebra R C]
variable {e : TauCeti.ConvolutionDual R C} {he : IsIdempotentElem e}

/-- Negation on `Coalgebra.CornerCoalgebra he` when `C` is an additive group. -/
instance instNeg : Neg (CornerCoalgebra he) :=
  ⟨fun x ↦ ⟨-x.val, by rw [map_neg, x.property]⟩⟩

/-- Subtraction on `Coalgebra.CornerCoalgebra he` when `C` is an additive group. -/
instance instSub : Sub (CornerCoalgebra he) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [map_sub, x.property, y.property]⟩⟩

@[simp, grind =] theorem val_neg (x : CornerCoalgebra he) : (-x).val = -x.val := (rfl)

@[simp, grind =] theorem val_sub (x y : CornerCoalgebra he) : (x - y).val = x.val - y.val := (rfl)

/-- `AddCommGroup` instance on `Coalgebra.CornerCoalgebra he` when `C` is an additive group. -/
instance instAddCommGroup : AddCommGroup (CornerCoalgebra he) where
  neg := (- ·)
  sub := (· - ·)
  zsmul := zsmulRec
  neg_add_cancel _ := CornerCoalgebra.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := CornerCoalgebra.ext (sub_eq_add_neg _ _)

end GroupStructure

end CornerCoalgebra

section CornerDualIso

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable {e : TauCeti.ConvolutionDual R C}

/-- **Radford's corner dual isomorphism**: for an idempotent `e : TauCeti.ConvolutionDual R C`,
the convolution dual algebra of the corner coalgebra `CornerCoalgebra he` is canonically isomorphic
as an `R`-algebra to the Peirce corner ring `he.Corner` (`e * C* * e`). -/
noncomputable def cornerCoalgebraDualAlgEquiv (he : IsIdempotentElem e) :
    TauCeti.ConvolutionDual R (CornerCoalgebra he) ≃ₐ[R] he.Corner where
  toFun φ :=
    ⟨WithConv.toConv (φ.ofConv ∘ₗ CornerCoalgebra.proj he),
      (Subsemigroup.mem_corner_iff he).mpr
        ⟨WithConv.ext <| LinearMap.ext fun c ↦ by
            rw [mul_apply_eq_eval_rightComodEndOfDual, WithConv.ofConv_toConv,
              LinearMap.comp_apply]
            exact congrArg φ.ofConv
              (LinearMap.congr_fun (CornerCoalgebra.proj_comp_rightComodEndOfDual he) c),
         WithConv.ext <| LinearMap.ext fun c ↦ by
            rw [mul_apply_eq_eval_leftComodEndOfDual, WithConv.ofConv_toConv,
              LinearMap.comp_apply]
            exact congrArg φ.ofConv
              (LinearMap.congr_fun (CornerCoalgebra.proj_comp_leftComodEndOfDual he) c)⟩⟩
  invFun a := WithConv.toConv (a.1.ofConv ∘ₗ CornerCoalgebra.incl he)
  left_inv φ := WithConv.ext <| LinearMap.ext fun x ↦ by
    change φ.ofConv (CornerCoalgebra.proj he x.val) = φ.ofConv x
    rw [CornerCoalgebra.proj_val]
  right_inv a := Subtype.ext <| WithConv.ext <| LinearMap.ext fun c ↦ by
    change a.1.ofConv (cornerProj e c) = a.1.ofConv c
    rw [eval_cornerProj, he.mul_corner_val, he.corner_val_mul]
  map_mul' φ ψ := Subtype.ext <| WithConv.ext <| LinearMap.ext fun c ↦ by
    change LinearMap.mul' R R (_root_.TensorProduct.map φ.ofConv ψ.ofConv
        (_root_.TensorProduct.map (CornerCoalgebra.proj he) (CornerCoalgebra.proj he)
          (Coalgebra.comul (R := R) (cornerProj e c)))) =
      LinearMap.mul' R R (_root_.TensorProduct.map
        (φ.ofConv ∘ₗ CornerCoalgebra.proj he) (ψ.ofConv ∘ₗ CornerCoalgebra.proj he)
        (Coalgebra.comul (R := R) c))
    have hinv := LinearMap.congr_fun (CornerCoalgebra.map_proj_comul_comp_cornerProj he) c
    simp only [LinearMap.comp_apply] at hinv
    rw [hinv, _root_.TensorProduct.map_map]
  map_add' _ _ := Subtype.ext <| WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  commutes' r := Subtype.ext <| WithConv.ext <| LinearMap.ext fun c ↦ by
    rw [IsIdempotentElem.Corner.val_algebraMap, WithConv.ofConv_smul, LinearMap.smul_apply]
    change (algebraMap R (TauCeti.ConvolutionDual R (CornerCoalgebra he)) r).ofConv
      (CornerCoalgebra.proj he c) = r • e.ofConv c
    rw [LinearMap.convAlgebraMap_apply, CornerCoalgebra.counit_apply, CornerCoalgebra.val_proj,
      eval_cornerProj, he.eq, he.eq]
    simp

/-- Underlying convolution-dual element of `Coalgebra.cornerCoalgebraDualAlgEquiv`. -/
theorem cornerCoalgebraDualAlgEquiv_val (he : IsIdempotentElem e)
    (φ : TauCeti.ConvolutionDual R (CornerCoalgebra he)) :
    (cornerCoalgebraDualAlgEquiv he φ).1 =
      WithConv.toConv (φ.ofConv ∘ₗ CornerCoalgebra.proj he) := (rfl)

@[simp, grind =]
theorem cornerCoalgebraDualAlgEquiv_apply (he : IsIdempotentElem e)
    (φ : TauCeti.ConvolutionDual R (CornerCoalgebra he)) (c : C) :
    (cornerCoalgebraDualAlgEquiv he φ).1.ofConv c =
      φ.ofConv (CornerCoalgebra.proj he c) := (rfl)

@[simp, grind =]
theorem cornerCoalgebraDualAlgEquiv_symm_apply (he : IsIdempotentElem e)
    (a : he.Corner) (x : CornerCoalgebra he) :
    ((cornerCoalgebraDualAlgEquiv he).symm a).ofConv x = a.1.ofConv x.val := (rfl)

end CornerDualIso

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: over `ℚ`, the finite-dimensional coalgebra `ℚ` has
`ratSubmodule ℚ ℚ (TauCeti.ConvolutionDual ℚ ℚ) = ⊤`. -/
theorem ratSubmodule_rat_eq_top :
    ratSubmodule ℚ ℚ (TauCeti.ConvolutionDual ℚ ℚ) = ⊤ :=
  ratSubmodule_eq_top_of_finite ℚ ℚ (TauCeti.ConvolutionDual ℚ ℚ)

/-- Negative `[Nontrivial]` witness: for the infinite-dimensional set-like coalgebra `ℕ →₀ ℚ`,
the unit `1` of `TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)` is not rational. -/
theorem one_notMem_ratSubmodule_finsupp_nat_rat :
    (1 : TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) ∉
      ratSubmodule ℚ (ℕ →₀ ℚ) (TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) := by
  intro h1
  have htop : ratSubmodule ℚ (ℕ →₀ ℚ) (TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ)) = ⊤ :=
    top_unique fun f _ ↦ by
      simpa only [smul_eq_mul, mul_one] using
        (ratSubmodule ℚ (ℕ →₀ ℚ) (TauCeti.ConvolutionDual ℚ (ℕ →₀ ℚ))).smul_mem f h1
  have : Module.Finite ℚ (ℕ →₀ ℚ) := finite_of_ratSubmodule_eq_top htop
  have : Fintype ℕ :=
    FiniteDimensional.fintypeBasisIndex (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

/-- Positive `[Nontrivial]` witness for Radford's corner coalgebra on `ℚ` at `e = 1`:
`cornerProj 1 = id`, `CornerCoalgebra IsIdempotentElem.one` is nontrivial, and
`cornerCoalgebraDualAlgEquiv` sends `1` to `1`. -/
theorem cornerCoalgebra_one_rat_nontrivial :
    let he : IsIdempotentElem (1 : TauCeti.ConvolutionDual ℚ ℚ) := IsIdempotentElem.one
    cornerProj (1 : TauCeti.ConvolutionDual ℚ ℚ) = LinearMap.id ∧
      Nontrivial (CornerCoalgebra he) ∧
      (cornerCoalgebraDualAlgEquiv he 1).1 = (1 : TauCeti.ConvolutionDual ℚ ℚ) := by
  let he : IsIdempotentElem (1 : TauCeti.ConvolutionDual ℚ ℚ) := IsIdempotentElem.one
  have hproj : cornerProj (1 : TauCeti.ConvolutionDual ℚ ℚ) = LinearMap.id :=
    LinearMap.ext fun q ↦ by
      rw [cornerProj_apply, leftComodEndOfDual_one, LeftComodEnd.one_apply,
        rightComodEndOfDual_one, TauCeti.Comodule.Hom.id_apply, LinearMap.id_apply]
  refine ⟨hproj,
    ⟨⟨⟨0, by simp [hproj]⟩, ⟨1, by simp [hproj]⟩,
      fun h ↦ zero_ne_one (congrArg CornerCoalgebra.val h)⟩⟩,
    ?_⟩
  rw [map_one (cornerCoalgebraDualAlgEquiv he), IsIdempotentElem.Corner.val_one]

/-- Degenerate boundary witness for Radford's corner coalgebra on `ℚ` at `e = 0`:
`cornerProj 0 = 0` and `CornerCoalgebra IsIdempotentElem.zero` is a subsingleton. -/
theorem cornerCoalgebra_zero_rat_subsingleton :
    let he : IsIdempotentElem (0 : TauCeti.ConvolutionDual ℚ ℚ) := IsIdempotentElem.zero
    cornerProj (0 : TauCeti.ConvolutionDual ℚ ℚ) = 0 ∧
      Subsingleton (CornerCoalgebra he) := by
  let he : IsIdempotentElem (0 : TauCeti.ConvolutionDual ℚ ℚ) := IsIdempotentElem.zero
  have hproj : cornerProj (0 : TauCeti.ConvolutionDual ℚ ℚ) = 0 :=
    LinearMap.ext fun q ↦ by
      simp [cornerProj_apply, rightComodEndOfDual_apply]
  refine ⟨hproj, ⟨fun x y ↦ CornerCoalgebra.ext ?_⟩⟩
  rw [← x.property, ← y.property, hproj, LinearMap.zero_apply, LinearMap.zero_apply]

end Witnesses

end Coalgebra
