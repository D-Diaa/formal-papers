module

public import PaperLib.GroupTheory.SemidirectProduct.MappingTorus
public import Mathlib.GroupTheory.Finiteness

/-!
# Base-Generated Subgroups, Orbit Subgroups, and Invariant Subgroup Pairs

This module develops the subgroup lattice, orbit-subgroup characterizations, finite-generation
reductions, and Feighn--Handel invariant subgroup pairs and bi-invariant subgroup triples in
semidirect products `FreeByCyclic` $= F \rtimes_\psi \mathbb{Z}$:
- Base-generated subgroups `FreeByCyclic.subgroupGeneratedBy`, their Galois closure law, and
  invariance under adjoining $\psi(L)$ or $\psi^{-1}(L)$.
- $\psi$-invariant subgroup pairs (`IsPsiInvariantSubgroupPair`, `IsPsiInvariantSubgroupPairFor`),
  $\psi$-bi-invariant triples (`IsPsiBiInvariantSubgroupTriple`,
  `IsPsiBiInvariantSubgroupTripleFor`), and `IsPsiBiInvariantSubgroupTriple.psiRestrictEquiv`.
- Orbit subgroups (`FreeByCyclic.orbitSubgroup`, `FreeByCyclic.fullOrbitSubgroup`), preimage
  characterizations, finite-generation reduction, subgroup tightening, and shift/non-tautology
  witnesses on `FreeGroup ℤ` and nontrivial groups.

## Main declarations

- `FreeByCyclic.subgroupGeneratedBy`: the subgroup $\langle \mathrm{inl}(L), t_\psi \rangle$.
- `IsPsiInvariantSubgroupPair`, `IsPsiInvariantSubgroupPairFor`: $\psi$-invariant subgroup pairs.
- `IsPsiBiInvariantSubgroupTriple`, `IsPsiBiInvariantSubgroupTripleFor`,
  `IsPsiBiInvariantSubgroupTriple.psiRestrictEquiv`: $\psi$-bi-invariant triples and restriction
  isomorphism $X^\sharp \simeq^* Y^\sharp$.
- `FreeByCyclic.orbitSubgroup`, `FreeByCyclic.fullOrbitSubgroup`,
  `FreeByCyclic.subgroupGeneratedBy_eq_fullOrbitSubgroup`,
  `FreeByCyclic.eq_subgroupGeneratedBy_iff_comap_inl`,
  `FreeByCyclic.exists_fg_subgroup_generated_by_of_fg`: orbit characterizations and finite
  generation of subgroups containing `FreeByCyclic.t`.
- `isPsiBiInvariantSubgroupTripleFor_of_tightening`,
  `IsPsiBiInvariantSubgroupTriple.tightening_right_eq`,
  `IsPsiBiInvariantSubgroupTriple.tightening_left_eq`: subgroup tightening along
  $E^\sharp \le \check{E} \le X^\sharp \sqcap Y^\sharp$.
- `freeGroupShiftTwo`, `freeGroupCoordHom`, `shiftCoreSubgroup`, `shiftLeftSubgroup`,
  `shiftRightSubgroup`, `shiftTopSubgroup`, `shiftMappingSubgroup`: proper-subgroup witnesses.
-/

@[expose] public section

section InvariantSubgroupPairs

variable {F : Type*} [Group F]

namespace FreeByCyclic

/-- The subgroup $\langle \mathrm{inl}(L), t_\psi \rangle \le F \rtimes_\psi \mathbb{Z}$ generated
by the embedded base subgroup $L \le F$ together with the stable letter `FreeByCyclic.t`. -/
def subgroupGeneratedBy (ψ : F ≃* F) (L : Subgroup F) : Subgroup (FreeByCyclic F ψ) :=
  Subgroup.closure
    (Set.range ((SemidirectProduct.inl : F →* FreeByCyclic F ψ) ∘ Subtype.val :
      L → FreeByCyclic F ψ) ∪ {t ψ})

/-- Definitional unfolding of `FreeByCyclic.subgroupGeneratedBy` via `Subgroup.closure`. -/
theorem subgroupGeneratedBy_def (ψ : F ≃* F) (L : Subgroup F) :
    subgroupGeneratedBy ψ L =
      Subgroup.closure
        (Set.range ((SemidirectProduct.inl : F →* FreeByCyclic F ψ) ∘ Subtype.val :
          L → FreeByCyclic F ψ) ∪ {t ψ}) := rfl

/-- For any $f \in L$, `SemidirectProduct.inl f` lies in `FreeByCyclic.subgroupGeneratedBy ψ L`. -/
theorem inl_mem_subgroupGeneratedBy (ψ : F ≃* F) {L : Subgroup F} {f : F} (hf : f ∈ L) :
    (SemidirectProduct.inl f : FreeByCyclic F ψ) ∈ subgroupGeneratedBy ψ L :=
  Subgroup.subset_closure (Or.inl ⟨⟨f, hf⟩, rfl⟩)

/-- `FreeByCyclic.t ψ` belongs to `FreeByCyclic.subgroupGeneratedBy ψ L` for every $L \le F$. -/
theorem t_mem_subgroupGeneratedBy (ψ : F ≃* F) (L : Subgroup F) :
    t ψ ∈ subgroupGeneratedBy ψ L := Subgroup.subset_closure (Or.inr rfl)

/-- The subgroup `FreeByCyclic.subgroupGeneratedBy ψ L` is contained in
$H \le F \rtimes_\psi \mathbb{Z}$ if and only if $\mathrm{inl}(f) \in H$ for all $f \in L$ and
$t_\psi \in H$. -/
theorem subgroupGeneratedBy_le_iff (ψ : F ≃* F) {L : Subgroup F}
    {H : Subgroup (FreeByCyclic F ψ)} :
    subgroupGeneratedBy ψ L ≤ H ↔
      (∀ f ∈ L, (SemidirectProduct.inl f : FreeByCyclic F ψ) ∈ H) ∧ t ψ ∈ H := by
  rw [subgroupGeneratedBy_def, Subgroup.closure_le, Set.union_subset_iff, Set.range_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨fun ⟨hL, ht⟩ ↦ ⟨fun f hf ↦ hL ⟨f, hf⟩, ht⟩,
    fun ⟨hL, ht⟩ ↦ ⟨fun ⟨f, hf⟩ ↦ hL f hf, ht⟩⟩

/-- Monotonicity of `FreeByCyclic.subgroupGeneratedBy` with respect to subgroup inclusion in $F$. -/
theorem subgroupGeneratedBy_mono (ψ : F ≃* F) {L₁ L₂ : Subgroup F} (h : L₁ ≤ L₂) :
    subgroupGeneratedBy ψ L₁ ≤ subgroupGeneratedBy ψ L₂ :=
  (subgroupGeneratedBy_le_iff ψ).mpr
    ⟨fun f hf ↦ inl_mem_subgroupGeneratedBy ψ (f := f) (h hf), t_mem_subgroupGeneratedBy ψ L₂⟩

/-- For any $f \in L$, `SemidirectProduct.inl (ψ f)` lies in `subgroupGeneratedBy ψ L`. -/
theorem inl_psi_mem_subgroupGeneratedBy (ψ : F ≃* F) {L : Subgroup F} {f : F} (hf : f ∈ L) :
    (SemidirectProduct.inl (ψ f) : FreeByCyclic F ψ) ∈ subgroupGeneratedBy ψ L := by
  rw [← t_inv_mul_inl_mul_t]
  exact mul_mem (mul_mem (inv_mem (t_mem_subgroupGeneratedBy ψ L))
    (inl_mem_subgroupGeneratedBy ψ hf)) (t_mem_subgroupGeneratedBy ψ L)

/-- For any $f \in L$, `SemidirectProduct.inl (ψ.symm f)` lies in `subgroupGeneratedBy ψ L`. -/
theorem inl_psi_symm_mem_subgroupGeneratedBy (ψ : F ≃* F) {L : Subgroup F} {f : F} (hf : f ∈ L) :
    (SemidirectProduct.inl (ψ.symm f) : FreeByCyclic F ψ) ∈ subgroupGeneratedBy ψ L := by
  have h1 := t_zpow_inv_mul_inl_mul_t_zpow ψ (-1) f
  simp only [neg_neg, zpow_one, zpow_neg_one] at h1
  have h2 : ψ⁻¹ f = ψ.symm f := rfl
  rw [h2] at h1
  rw [← h1]
  exact mul_mem (mul_mem (t_mem_subgroupGeneratedBy ψ L)
    (inl_mem_subgroupGeneratedBy ψ hf)) (inv_mem (t_mem_subgroupGeneratedBy ψ L))

/-- Adjoining $\psi(L)$ to $L \le F$ leaves `FreeByCyclic.subgroupGeneratedBy` unchanged. -/
theorem subgroupGeneratedBy_sup_map_psi (ψ : F ≃* F) (L : Subgroup F) :
    subgroupGeneratedBy ψ (L ⊔ L.map ψ.toMonoidHom) = subgroupGeneratedBy ψ L := by
  refine le_antisymm ((subgroupGeneratedBy_le_iff ψ).mpr ⟨?_, t_mem_subgroupGeneratedBy ψ L⟩)
    (subgroupGeneratedBy_mono ψ le_sup_left)
  have hle : L ⊔ L.map ψ.toMonoidHom ≤
      (subgroupGeneratedBy ψ L).comap (SemidirectProduct.inl : F →* FreeByCyclic F ψ) := by
    rw [sup_le_iff]
    refine ⟨fun f hf ↦ inl_mem_subgroupGeneratedBy ψ hf, ?_⟩
    rintro g ⟨f, hf, rfl⟩
    exact inl_psi_mem_subgroupGeneratedBy ψ hf
  exact fun f hf ↦ hle hf

/-- Adjoining $\psi^{-1}(L)$ to $L \le F$ leaves `FreeByCyclic.subgroupGeneratedBy` unchanged. -/
theorem subgroupGeneratedBy_sup_map_psi_symm (ψ : F ≃* F) (L : Subgroup F) :
    subgroupGeneratedBy ψ (L ⊔ L.map ψ.symm.toMonoidHom) = subgroupGeneratedBy ψ L := by
  refine le_antisymm ((subgroupGeneratedBy_le_iff ψ).mpr ⟨?_, t_mem_subgroupGeneratedBy ψ L⟩)
    (subgroupGeneratedBy_mono ψ le_sup_left)
  have hle : L ⊔ L.map ψ.symm.toMonoidHom ≤
      (subgroupGeneratedBy ψ L).comap (SemidirectProduct.inl : F →* FreeByCyclic F ψ) := by
    rw [sup_le_iff]
    refine ⟨fun f hf ↦ inl_mem_subgroupGeneratedBy ψ hf, ?_⟩
    rintro g ⟨f, hf, rfl⟩
    exact inl_psi_symm_mem_subgroupGeneratedBy ψ hf
  exact fun f hf ↦ hle hf

end FreeByCyclic

/-- A pair of subgroups $(Z^\sharp, X^\sharp)$ of $F$ is a $\psi$-invariant subgroup pair if
$Z^\sharp = X^\sharp \sqcup \psi(X^\sharp)$. -/
def IsPsiInvariantSubgroupPair (ψ : F ≃* F) (Zsharp Xsharp : Subgroup F) : Prop :=
  Zsharp = Xsharp ⊔ Xsharp.map ψ.toMonoidHom

/-- Definitional unfolding of `IsPsiInvariantSubgroupPair`. -/
@[simp, grind =]
theorem isPsiInvariantSubgroupPair_iff (ψ : F ≃* F) (Zsharp Xsharp : Subgroup F) :
    IsPsiInvariantSubgroupPair ψ Zsharp Xsharp ↔
      Zsharp = Xsharp ⊔ Xsharp.map ψ.toMonoidHom := Iff.rfl

/-- A pair of subgroups $(Z^\sharp, X^\sharp)$ of $F$ is a $\psi$-invariant subgroup pair for
$H \le F \rtimes_\psi \mathbb{Z}$ if $(Z^\sharp, X^\sharp)$ is $\psi$-invariant and
$H = \langle \mathrm{inl}(X^\sharp), t_\psi \rangle$. -/
def IsPsiInvariantSubgroupPairFor (ψ : F ≃* F)
    (H : Subgroup (FreeByCyclic F ψ)) (Zsharp Xsharp : Subgroup F) : Prop :=
  IsPsiInvariantSubgroupPair ψ Zsharp Xsharp ∧ H = FreeByCyclic.subgroupGeneratedBy ψ Xsharp

/-- Definitional unfolding of `IsPsiInvariantSubgroupPairFor`. -/
@[simp, grind =]
theorem isPsiInvariantSubgroupPairFor_iff (ψ : F ≃* F)
    (H : Subgroup (FreeByCyclic F ψ)) (Zsharp Xsharp : Subgroup F) :
    IsPsiInvariantSubgroupPairFor ψ H Zsharp Xsharp ↔
      IsPsiInvariantSubgroupPair ψ Zsharp Xsharp ∧
        H = FreeByCyclic.subgroupGeneratedBy ψ Xsharp := Iff.rfl

/-- Projection to `IsPsiInvariantSubgroupPair` from `IsPsiInvariantSubgroupPairFor`. -/
theorem IsPsiInvariantSubgroupPairFor.isPsiInvariant {ψ : F ≃* F}
    {H : Subgroup (FreeByCyclic F ψ)} {Zsharp Xsharp : Subgroup F}
    (h : IsPsiInvariantSubgroupPairFor ψ H Zsharp Xsharp) :
    IsPsiInvariantSubgroupPair ψ Zsharp Xsharp := h.1

/-- Subgroup generation identity from `IsPsiInvariantSubgroupPairFor`. -/
theorem IsPsiInvariantSubgroupPairFor.eq_subgroupGeneratedBy {ψ : F ≃* F}
    {H : Subgroup (FreeByCyclic F ψ)} {Zsharp Xsharp : Subgroup F}
    (h : IsPsiInvariantSubgroupPairFor ψ H Zsharp Xsharp) :
    H = FreeByCyclic.subgroupGeneratedBy ψ Xsharp := h.2

/-- A quadruple of subgroups $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$ of $F$ is a
$\psi$-bi-invariant subgroup triple if $Y^\sharp = E^\sharp \sqcup \psi(E^\sharp)$,
$X^\sharp = E^\sharp \sqcup \psi^{-1}(E^\sharp)$, and $Z^\sharp = X^\sharp \sqcup Y^\sharp$. -/
def IsPsiBiInvariantSubgroupTriple (ψ : F ≃* F)
    (Zsharp Ysharp Xsharp Esharp : Subgroup F) : Prop :=
  IsPsiInvariantSubgroupPair ψ Ysharp Esharp ∧
    IsPsiInvariantSubgroupPair ψ.symm Xsharp Esharp ∧
    Zsharp = Xsharp ⊔ Ysharp

/-- Definitional unfolding of `IsPsiBiInvariantSubgroupTriple`. -/
@[simp, grind =]
theorem isPsiBiInvariantSubgroupTriple_iff (ψ : F ≃* F)
    (Zsharp Ysharp Xsharp Esharp : Subgroup F) :
    IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp ↔
      IsPsiInvariantSubgroupPair ψ Ysharp Esharp ∧
        IsPsiInvariantSubgroupPair ψ.symm Xsharp Esharp ∧
        Zsharp = Xsharp ⊔ Ysharp := Iff.rfl

/-- In `IsPsiBiInvariantSubgroupTriple`, the pair $(Y^\sharp, E^\sharp)$ is $\psi$-invariant. -/
theorem IsPsiBiInvariantSubgroupTriple.right_eq {ψ : F ≃* F}
    {Zsharp Ysharp Xsharp Esharp : Subgroup F}
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    IsPsiInvariantSubgroupPair ψ Ysharp Esharp := h.1

/-- In `IsPsiBiInvariantSubgroupTriple`, $(X^\sharp, E^\sharp)$ is $\psi^{-1}$-invariant. -/
theorem IsPsiBiInvariantSubgroupTriple.left_eq {ψ : F ≃* F}
    {Zsharp Ysharp Xsharp Esharp : Subgroup F}
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    IsPsiInvariantSubgroupPair ψ.symm Xsharp Esharp := h.2.1

/-- In `IsPsiBiInvariantSubgroupTriple`, $Z^\sharp = X^\sharp \sqcup Y^\sharp$. -/
theorem IsPsiBiInvariantSubgroupTriple.top_eq {ψ : F ≃* F}
    {Zsharp Ysharp Xsharp Esharp : Subgroup F}
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    Zsharp = Xsharp ⊔ Ysharp := h.2.2

/-- A quadruple $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$ of subgroups of $F$ is a
$\psi$-bi-invariant subgroup triple for $H \le F \rtimes_\psi \mathbb{Z}$ if it is
$\psi$-bi-invariant and $H = \langle \mathrm{inl}(E^\sharp), t_\psi \rangle$. -/
def IsPsiBiInvariantSubgroupTripleFor (ψ : F ≃* F)
    (H : Subgroup (FreeByCyclic F ψ)) (Zsharp Ysharp Xsharp Esharp : Subgroup F) : Prop :=
  IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp ∧
    H = FreeByCyclic.subgroupGeneratedBy ψ Esharp

/-- Definitional unfolding of `IsPsiBiInvariantSubgroupTripleFor`. -/
@[simp, grind =]
theorem isPsiBiInvariantSubgroupTripleFor_iff (ψ : F ≃* F)
    (H : Subgroup (FreeByCyclic F ψ)) (Zsharp Ysharp Xsharp Esharp : Subgroup F) :
    IsPsiBiInvariantSubgroupTripleFor ψ H Zsharp Ysharp Xsharp Esharp ↔
      IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp ∧
        H = FreeByCyclic.subgroupGeneratedBy ψ Esharp := Iff.rfl

/-- Projection to `IsPsiBiInvariantSubgroupTriple` from `IsPsiBiInvariantSubgroupTripleFor`. -/
theorem IsPsiBiInvariantSubgroupTripleFor.isPsiBiInvariant {ψ : F ≃* F}
    {H : Subgroup (FreeByCyclic F ψ)} {Zsharp Ysharp Xsharp Esharp : Subgroup F}
    (h : IsPsiBiInvariantSubgroupTripleFor ψ H Zsharp Ysharp Xsharp Esharp) :
    IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp := h.1

/-- Subgroup generation identity from `IsPsiBiInvariantSubgroupTripleFor`. -/
theorem IsPsiBiInvariantSubgroupTripleFor.eq_subgroupGeneratedBy {ψ : F ≃* F}
    {H : Subgroup (FreeByCyclic F ψ)} {Zsharp Ysharp Xsharp Esharp : Subgroup F}
    (h : IsPsiBiInvariantSubgroupTripleFor ψ H Zsharp Ysharp Xsharp Esharp) :
    H = FreeByCyclic.subgroupGeneratedBy ψ Esharp := h.2

namespace IsPsiBiInvariantSubgroupTriple

variable {ψ : F ≃* F} {Zsharp Ysharp Xsharp Esharp : Subgroup F}

/-- For a $\psi$-bi-invariant subgroup triple $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$, the
image of $X^\sharp$ under $\psi$ equals $Y^\sharp$. -/
theorem map_psi_eq (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    Xsharp.map ψ.toMonoidHom = Ysharp := by
  have hX : Xsharp = Esharp ⊔ Esharp.map ψ.symm.toMonoidHom := h.left_eq
  have hY : Ysharp = Esharp ⊔ Esharp.map ψ.toMonoidHom := h.right_eq
  rw [hX, hY, Subgroup.map_sup, Subgroup.map_map]
  have hcomp : ψ.toMonoidHom.comp ψ.symm.toMonoidHom = MonoidHom.id F := by
    ext x
    exact ψ.apply_symm_apply x
  rw [hcomp, Subgroup.map_id, sup_comm]

/-- For a $\psi$-bi-invariant subgroup triple $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$, the
image of $Y^\sharp$ under $\psi^{-1}$ equals $X^\sharp$. -/
theorem map_psi_symm_eq (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    Ysharp.map ψ.symm.toMonoidHom = Xsharp := by
  have hX : Xsharp = Esharp ⊔ Esharp.map ψ.symm.toMonoidHom := h.left_eq
  have hY : Ysharp = Esharp ⊔ Esharp.map ψ.toMonoidHom := h.right_eq
  rw [hX, hY, Subgroup.map_sup, Subgroup.map_map]
  have hcomp : ψ.symm.toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id F := by
    ext x
    exact ψ.symm_apply_apply x
  rw [hcomp, Subgroup.map_id, sup_comm]

/-- If $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$ is $\psi$-bi-invariant, then
$(Z^\sharp, X^\sharp)$ is $\psi$-invariant. -/
theorem isPsiInvariantSubgroupPair_right
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    IsPsiInvariantSubgroupPair ψ Zsharp Xsharp := by
  rw [isPsiInvariantSubgroupPair_iff, h.top_eq, h.map_psi_eq]

/-- If $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$ is $\psi$-bi-invariant, then
$(Z^\sharp, Y^\sharp)$ is $\psi^{-1}$-invariant. -/
theorem isPsiInvariantSubgroupPair_left
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    IsPsiInvariantSubgroupPair ψ.symm Zsharp Ysharp := by
  rw [isPsiInvariantSubgroupPair_iff, h.top_eq, h.map_psi_symm_eq, sup_comm]

/-- Restricting $\psi$ to $X^\sharp$ on a $\psi$-bi-invariant subgroup triple yields a canonical
group isomorphism $X^\sharp \simeq^* Y^\sharp$. -/
def psiRestrictEquiv (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    Xsharp ≃* Ysharp :=
  (ψ.subgroupMap Xsharp).trans (MulEquiv.subgroupCongr h.map_psi_eq)

/-- Definitional unfolding of `IsPsiBiInvariantSubgroupTriple.psiRestrictEquiv`. -/
theorem psiRestrictEquiv_def (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    h.psiRestrictEquiv = (ψ.subgroupMap Xsharp).trans (MulEquiv.subgroupCongr h.map_psi_eq) := rfl

/-- `IsPsiBiInvariantSubgroupTriple.psiRestrictEquiv` acts as $\psi$ upon coercion to $F$. -/
@[simp, grind =]
theorem coe_psiRestrictEquiv (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp)
    (x : Xsharp) : (h.psiRestrictEquiv x : F) = ψ x := rfl

/-- `IsPsiBiInvariantSubgroupTriple.psiRestrictEquiv.symm` coerces to $\psi^{-1}$ in $F$. -/
@[simp, grind =]
theorem coe_psiRestrictEquiv_symm
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) (y : Ysharp) :
    (h.psiRestrictEquiv.symm y : F) = ψ.symm y := rfl

/-- In `FreeByCyclic`, the subgroup generated by $\mathrm{inl}(X^\sharp)$ and `FreeByCyclic.t`
equals the subgroup generated by $\mathrm{inl}(E^\sharp)$ and `FreeByCyclic.t`. -/
theorem subgroupGeneratedBy_eq_left
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    FreeByCyclic.subgroupGeneratedBy ψ Xsharp = FreeByCyclic.subgroupGeneratedBy ψ Esharp := by
  have hX : Xsharp = Esharp ⊔ Esharp.map ψ.symm.toMonoidHom := h.left_eq
  rw [hX, FreeByCyclic.subgroupGeneratedBy_sup_map_psi_symm]

/-- In `FreeByCyclic`, the subgroup generated by $\mathrm{inl}(Y^\sharp)$ and `FreeByCyclic.t`
equals the subgroup generated by $\mathrm{inl}(E^\sharp)$ and `FreeByCyclic.t`. -/
theorem subgroupGeneratedBy_eq_right
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    FreeByCyclic.subgroupGeneratedBy ψ Ysharp = FreeByCyclic.subgroupGeneratedBy ψ Esharp := by
  have hY : Ysharp = Esharp ⊔ Esharp.map ψ.toMonoidHom := h.right_eq
  rw [hY, FreeByCyclic.subgroupGeneratedBy_sup_map_psi]

/-- In `FreeByCyclic`, the subgroup generated by $\mathrm{inl}(Z^\sharp)$ and `FreeByCyclic.t`
equals the subgroup generated by $\mathrm{inl}(E^\sharp)$ and `FreeByCyclic.t`. -/
theorem subgroupGeneratedBy_eq_top
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp) :
    FreeByCyclic.subgroupGeneratedBy ψ Zsharp = FreeByCyclic.subgroupGeneratedBy ψ Esharp := by
  have hZ : Zsharp = Xsharp ⊔ Xsharp.map ψ.toMonoidHom := h.isPsiInvariantSubgroupPair_right
  rw [hZ, FreeByCyclic.subgroupGeneratedBy_sup_map_psi, h.subgroupGeneratedBy_eq_left]

end IsPsiBiInvariantSubgroupTriple

namespace FreeByCyclic

/-- The $\psi$-orbit subgroup $\mathcal{O}_\psi(L) = \bigsqcup_{i \in \mathbb{Z}} \psi^i(L) \le F$
generated by all $\mathbb{Z}$-iterates of $L$ under $\psi$. -/
def orbitSubgroup (ψ : F ≃* F) (L : Subgroup F) : Subgroup F :=
  ⨆ i : ℤ, L.map (ψ ^ i).toMonoidHom

/-- Definitional unfolding of `FreeByCyclic.orbitSubgroup` as an indexed subgroup join. -/
theorem orbitSubgroup_def (ψ : F ≃* F) (L : Subgroup F) :
    orbitSubgroup ψ L = ⨆ i : ℤ, L.map (ψ ^ i).toMonoidHom := rfl

/-- The base subgroup $L$ is contained in `FreeByCyclic.orbitSubgroup ψ L`. -/
theorem le_orbitSubgroup (ψ : F ≃* F) (L : Subgroup F) : L ≤ orbitSubgroup ψ L := by
  intro f hf
  refine Subgroup.mem_iSup_of_mem (0 : ℤ) ?_
  exact ⟨f, hf, by simp⟩

/-- `FreeByCyclic.orbitSubgroup` is invariant under every integer power $\psi^k$. -/
theorem map_zpow_le_orbitSubgroup (ψ : F ≃* F) (L : Subgroup F) (k : ℤ) :
    (orbitSubgroup ψ L).map (ψ ^ k).toMonoidHom ≤ orbitSubgroup ψ L := by
  rw [orbitSubgroup_def, Subgroup.map_iSup]
  refine iSup_le fun i ↦ ?_
  rw [Subgroup.map_map]
  refine le_trans ?_ (le_iSup (fun j : ℤ ↦ L.map (ψ ^ j).toMonoidHom) (k + i))
  rintro x ⟨f, hf, rfl⟩
  refine ⟨f, hf, ?_⟩
  rw [zpow_add]
  rfl

/-- `FreeByCyclic.orbitSubgroup ψ L` is contained in the preimage of
`FreeByCyclic.subgroupGeneratedBy ψ L` under `SemidirectProduct.inl`. -/
theorem orbitSubgroup_le_comap_subgroupGeneratedBy (ψ : F ≃* F) (L : Subgroup F) :
    orbitSubgroup ψ L ≤ (subgroupGeneratedBy ψ L).comap SemidirectProduct.inl := by
  refine iSup_le fun i ↦ ?_
  rintro g ⟨f, hf, rfl⟩
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, ← t_zpow_inv_mul_inl_mul_t_zpow]
  exact mul_mem (mul_mem (zpow_mem (t_mem_subgroupGeneratedBy ψ L) (-i))
    (inl_mem_subgroupGeneratedBy ψ hf)) (zpow_mem (t_mem_subgroupGeneratedBy ψ L) i)

/-- The full orbit subgroup of `FreeByCyclic F ψ` consisting of elements whose $F$-component lies
in `FreeByCyclic.orbitSubgroup ψ L`. -/
def fullOrbitSubgroup (ψ : F ≃* F) (L : Subgroup F) : Subgroup (FreeByCyclic F ψ) where
  carrier := {x | x.left ∈ orbitSubgroup ψ L}
  one_mem' := one_mem (orbitSubgroup ψ L)
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, SemidirectProduct.mul_left, zpowersHom_apply]
    refine mul_mem hx ?_
    let n : ℤ := Multiplicative.toAdd x.right
    have hn : (ψ⁻¹ ^ n) y.left = (ψ ^ (-n)) y.left := by
      rw [inv_zpow, zpow_neg]
    rw [hn]
    exact map_zpow_le_orbitSubgroup ψ L (-n) ⟨y.left, hy, rfl⟩
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq, SemidirectProduct.inv_left, zpowersHom_apply, toAdd_inv]
    let n : ℤ := Multiplicative.toAdd x.right
    have hn : (ψ⁻¹ ^ (-n)) x.left⁻¹ = (ψ ^ n) x.left⁻¹ := by
      rw [inv_zpow, ← zpow_neg, neg_neg]
    rw [hn]
    exact map_zpow_le_orbitSubgroup ψ L n ⟨x.left⁻¹, inv_mem hx, rfl⟩

/-- Carrier-set characterization of `FreeByCyclic.fullOrbitSubgroup`. -/
theorem fullOrbitSubgroup_def (ψ : F ≃* F) (L : Subgroup F) :
    (fullOrbitSubgroup ψ L : Set (FreeByCyclic F ψ)) = {x | x.left ∈ orbitSubgroup ψ L} := rfl

/-- An element $x \in F \rtimes_\psi \mathbb{Z}$ belongs to `FreeByCyclic.fullOrbitSubgroup ψ L` if
and only if $x.\mathrm{left}$ belongs to `FreeByCyclic.orbitSubgroup ψ L`. -/
@[simp, grind =]
theorem mem_fullOrbitSubgroup_iff (ψ : F ≃* F) (L : Subgroup F) (x : FreeByCyclic F ψ) :
    x ∈ fullOrbitSubgroup ψ L ↔ x.left ∈ orbitSubgroup ψ L := Iff.rfl

/-- The subgroup $\langle \mathrm{inl}(L), t_\psi \rangle$ of `FreeByCyclic` coincides with
`FreeByCyclic.fullOrbitSubgroup ψ L`. -/
theorem subgroupGeneratedBy_eq_fullOrbitSubgroup (ψ : F ≃* F) (L : Subgroup F) :
    subgroupGeneratedBy ψ L = fullOrbitSubgroup ψ L := by
  refine le_antisymm ((subgroupGeneratedBy_le_iff ψ).mpr ⟨?_, ?_⟩) ?_
  · intro f hf
    rw [mem_fullOrbitSubgroup_iff, SemidirectProduct.left_inl]
    exact le_orbitSubgroup ψ L hf
  · rw [mem_fullOrbitSubgroup_iff, left_t]
    exact one_mem (orbitSubgroup ψ L)
  · intro x hx
    rw [← eq_inl_mul_t_zpow ψ x]
    exact mul_mem (orbitSubgroup_le_comap_subgroupGeneratedBy ψ L hx)
      (zpow_mem (t_mem_subgroupGeneratedBy ψ L) (Multiplicative.toAdd x.right))

/-- The preimage of $\langle \mathrm{inl}(L), t_\psi \rangle$ under `SemidirectProduct.inl` is
`FreeByCyclic.orbitSubgroup ψ L`. -/
@[simp, grind =]
theorem comap_inl_subgroupGeneratedBy (ψ : F ≃* F) (L : Subgroup F) :
    (subgroupGeneratedBy ψ L).comap SemidirectProduct.inl = orbitSubgroup ψ L := by
  ext f
  simp [subgroupGeneratedBy_eq_fullOrbitSubgroup]

/-- A subgroup $H \le F \rtimes_\psi \mathbb{Z}$ equals $\langle \mathrm{inl}(L), t_\psi \rangle$
if and only if $t_\psi \in H$ and $\mathrm{inl}^{-1}(H) = \mathcal{O}_\psi(L)$. -/
theorem eq_subgroupGeneratedBy_iff_comap_inl (ψ : F ≃* F) (H : Subgroup (FreeByCyclic F ψ))
    (L : Subgroup F) :
    H = subgroupGeneratedBy ψ L ↔
      t ψ ∈ H ∧ H.comap SemidirectProduct.inl = orbitSubgroup ψ L := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hcomap⟩ ↦ ?_⟩
  · subst h
    exact ⟨t_mem_subgroupGeneratedBy ψ L, comap_inl_subgroupGeneratedBy ψ L⟩
  · rw [subgroupGeneratedBy_eq_fullOrbitSubgroup]
    ext x
    have hx : x ∈ H ↔ x.left ∈ H.comap SemidirectProduct.inl := by
      conv_lhs => rw [← eq_inl_mul_t_zpow ψ x]
      exact mul_mem_cancel_right (zpow_mem ht (Multiplicative.toAdd x.right))
    rw [hx, hcomap, mem_fullOrbitSubgroup_iff]

/-- Every finitely generated subgroup $H \le F \rtimes_\psi \mathbb{Z}$ containing `FreeByCyclic.t`
has the form $\langle \mathrm{inl}(L_0), t_\psi \rangle$ for some finitely generated subgroup
$L_0 \le F$. -/
theorem exists_fg_subgroup_generated_by_of_fg (ψ : F ≃* F) (H : Subgroup (FreeByCyclic F ψ))
    (hFG : H.FG) (ht : t ψ ∈ H) :
    ∃ L₀ : Subgroup F, L₀.FG ∧ H = subgroupGeneratedBy ψ L₀ := by
  rcases (Subgroup.fg_iff H).mp hFG with ⟨S, hS, hSfin⟩
  refine ⟨Subgroup.closure (SemidirectProduct.left '' S),
    (Subgroup.fg_iff _).mpr ⟨SemidirectProduct.left '' S, rfl, hSfin.image _⟩, ?_⟩
  refine le_antisymm ?_ ((subgroupGeneratedBy_le_iff ψ).mpr ⟨?_, ht⟩)
  · rw [← hS, Subgroup.closure_le]
    intro x hx
    rw [← eq_inl_mul_t_zpow ψ x]
    exact mul_mem
      (inl_mem_subgroupGeneratedBy ψ (f := x.left) (Subgroup.subset_closure ⟨x, hx, rfl⟩))
      (zpow_mem (t_mem_subgroupGeneratedBy ψ _) (Multiplicative.toAdd x.right))
  · have hle : Subgroup.closure (SemidirectProduct.left '' S) ≤
        H.comap SemidirectProduct.inl := by
      rw [Subgroup.closure_le]
      rintro f ⟨x, hx, rfl⟩
      have hxH : x ∈ H := by
        rw [← hS]
        exact Subgroup.subset_closure hx
      rw [← eq_inl_mul_t_zpow ψ x] at hxH
      exact (mul_mem_cancel_right (zpow_mem ht (Multiplicative.toAdd x.right))).mp hxH
    exact fun f hf ↦ hle hf

end FreeByCyclic

namespace IsPsiBiInvariantSubgroupTriple

variable {ψ : F ≃* F} {Zsharp Ysharp Xsharp Esharp ECheck : Subgroup F}

/-- For a $\psi$-bi-invariant subgroup triple $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$, a
subgroup $H \le F \rtimes_\psi \mathbb{Z}$ equals $\langle \mathrm{inl}(E^\sharp), t_\psi \rangle$
if and only if $t_\psi \in H$ and $\mathrm{inl}^{-1}(H) = \mathcal{O}_\psi(Z^\sharp)$. -/
theorem eq_subgroupGeneratedBy_iff_comap_inl
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp)
    (H : Subgroup (FreeByCyclic F ψ)) :
    H = FreeByCyclic.subgroupGeneratedBy ψ Esharp ↔
      FreeByCyclic.t ψ ∈ H ∧
        H.comap SemidirectProduct.inl = FreeByCyclic.orbitSubgroup ψ Zsharp := by
  rw [← h.subgroupGeneratedBy_eq_top, FreeByCyclic.eq_subgroupGeneratedBy_iff_comap_inl]

/-- For a $\psi$-bi-invariant subgroup triple $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$ and an
intermediate subgroup $E^\sharp \le \check{E} \le Y^\sharp$, the tightened right subgroup
$\check{E} \sqcup \psi(\check{E})$ equals $Y^\sharp \sqcup \psi(\check{E})$. -/
theorem tightening_right_eq
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp)
    (hE : Esharp ≤ ECheck) (hEY : ECheck ≤ Ysharp) :
    ECheck ⊔ ECheck.map ψ.toMonoidHom = Ysharp ⊔ ECheck.map ψ.toMonoidHom := by
  have hY : Ysharp = Esharp ⊔ Esharp.map ψ.toMonoidHom := h.right_eq
  refine le_antisymm (sup_le (hEY.trans le_sup_left) le_sup_right) (sup_le ?_ le_sup_right)
  rw [hY]
  exact sup_le (hE.trans le_sup_left) ((Subgroup.map_mono hE).trans le_sup_right)

/-- For a $\psi$-bi-invariant subgroup triple $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$ and an
intermediate subgroup $E^\sharp \le \check{E} \le X^\sharp$, the tightened left subgroup
$\check{E} \sqcup \psi^{-1}(\check{E})$ equals $X^\sharp \sqcup \psi^{-1}(\check{E})$. -/
theorem tightening_left_eq
    (h : IsPsiBiInvariantSubgroupTriple ψ Zsharp Ysharp Xsharp Esharp)
    (hE : Esharp ≤ ECheck) (hEX : ECheck ≤ Xsharp) :
    ECheck ⊔ ECheck.map ψ.symm.toMonoidHom = Xsharp ⊔ ECheck.map ψ.symm.toMonoidHom := by
  have hX : Xsharp = Esharp ⊔ Esharp.map ψ.symm.toMonoidHom := h.left_eq
  refine le_antisymm (sup_le (hEX.trans le_sup_left) le_sup_right) (sup_le ?_ le_sup_right)
  rw [hX]
  exact sup_le (hE.trans le_sup_left) ((Subgroup.map_mono hE).trans le_sup_right)

end IsPsiBiInvariantSubgroupTriple

/-- For any subgroup $L \le F$, the quadruple
$((L \sqcup \psi^{-1}(L)) \sqcup (L \sqcup \psi(L)),\ L \sqcup \psi(L),\ L \sqcup \psi^{-1}(L),\ L)$
is a $\psi$-bi-invariant subgroup triple for $H = \langle \mathrm{inl}(L), t_\psi \rangle$. -/
theorem isPsiBiInvariantSubgroupTripleFor_of_subgroup (ψ : F ≃* F) (L : Subgroup F) :
    IsPsiBiInvariantSubgroupTripleFor ψ (FreeByCyclic.subgroupGeneratedBy ψ L)
      ((L ⊔ L.map ψ.symm.toMonoidHom) ⊔ (L ⊔ L.map ψ.toMonoidHom))
      (L ⊔ L.map ψ.toMonoidHom) (L ⊔ L.map ψ.symm.toMonoidHom) L :=
  ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-- Tightening a $\psi$-bi-invariant subgroup triple $(Z^\sharp, Y^\sharp, X^\sharp, E^\sharp)$ for
$H$ along an intermediate subgroup $E^\sharp \le \check{E} \le X^\sharp \sqcap Y^\sharp$ produces a
$\psi$-bi-invariant subgroup triple for the same subgroup $H$. -/
theorem isPsiBiInvariantSubgroupTripleFor_of_tightening {ψ : F ≃* F}
    {H : Subgroup (FreeByCyclic F ψ)} {Zsharp Ysharp Xsharp Esharp ECheck : Subgroup F}
    (h : IsPsiBiInvariantSubgroupTripleFor ψ H Zsharp Ysharp Xsharp Esharp)
    (hE : Esharp ≤ ECheck) (hEXY : ECheck ≤ Xsharp ⊓ Ysharp) :
    IsPsiBiInvariantSubgroupTripleFor ψ H
      ((ECheck ⊔ ECheck.map ψ.symm.toMonoidHom) ⊔ (ECheck ⊔ ECheck.map ψ.toMonoidHom))
      (ECheck ⊔ ECheck.map ψ.toMonoidHom)
      (ECheck ⊔ ECheck.map ψ.symm.toMonoidHom)
      ECheck := by
  have hEX : ECheck ≤ Xsharp := hEXY.trans inf_le_left
  have hH : H = FreeByCyclic.subgroupGeneratedBy ψ ECheck := by
    rw [h.eq_subgroupGeneratedBy]
    refine le_antisymm (FreeByCyclic.subgroupGeneratedBy_mono ψ hE) ?_
    rw [← h.isPsiBiInvariant.subgroupGeneratedBy_eq_left]
    exact FreeByCyclic.subgroupGeneratedBy_mono ψ hEX
  exact ⟨⟨rfl, rfl, rfl⟩, hH⟩

end InvariantSubgroupPairs

section ShiftWitnesses

/-- The even-step shift automorphism on `FreeGroup ℤ` sending $e_k \mapsto e_{k + 2}$. -/
def freeGroupShiftTwo : FreeGroup ℤ ≃* FreeGroup ℤ :=
  FreeGroup.freeGroupCongr (Equiv.addRight (2 : ℤ))

/-- Definitional unfolding of `freeGroupShiftTwo` via `FreeGroup.freeGroupCongr`. -/
theorem freeGroupShiftTwo_def :
    freeGroupShiftTwo = FreeGroup.freeGroupCongr (Equiv.addRight (2 : ℤ)) := rfl

/-- Evaluating `freeGroupShiftTwo` on $e_k$ yields $e_{k + 2}$. -/
@[simp, grind =]
theorem freeGroupShiftTwo_of (k : ℤ) :
    freeGroupShiftTwo (FreeGroup.of k) = FreeGroup.of (k + 2) := by simp [freeGroupShiftTwo_def]

/-- Evaluating `freeGroupShiftTwo.symm` on $e_k$ yields $e_{k - 2}$. -/
@[simp, grind =]
theorem freeGroupShiftTwo_symm_of (k : ℤ) :
    freeGroupShiftTwo.symm (FreeGroup.of k) = FreeGroup.of (k - 2) := by
  simp [freeGroupShiftTwo_def, sub_eq_add_neg]

/-- Evaluating the $i$-th integer power of `freeGroupShiftTwo` on the $k$-th free generator yields
the $(k + 2i)$-th free generator. -/
@[simp, grind =]
theorem freeGroupShiftTwo_zpow_of (i k : ℤ) :
    (freeGroupShiftTwo ^ i) (FreeGroup.of k) = FreeGroup.of (k + 2 * i) := by
  induction i using Int.induction_on generalizing k with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, MulAut.mul_apply, freeGroupShiftTwo_of, ih]
    congr 1
    omega
  | pred n ih =>
    have hinv : freeGroupShiftTwo⁻¹ (FreeGroup.of k) = FreeGroup.of (k - 2) :=
      freeGroupShiftTwo_symm_of k
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply, hinv, ih]
    congr 1
    omega

/-- The $k$-th coordinate exponent homomorphism from `FreeGroup ℤ` to `Multiplicative ℤ`. -/
def freeGroupCoordHom (k : ℤ) : FreeGroup ℤ →* Multiplicative ℤ :=
  FreeGroup.lift fun i ↦ if i = k then Multiplicative.ofAdd 1 else 1

/-- Definitional unfolding of `freeGroupCoordHom` via `FreeGroup.lift`. -/
theorem freeGroupCoordHom_def (k : ℤ) :
    freeGroupCoordHom k = FreeGroup.lift fun i ↦ if i = k then Multiplicative.ofAdd 1 else 1 := rfl

/-- `freeGroupCoordHom k` sends `FreeGroup.of i` to `Multiplicative.ofAdd 1` if $i = k$ else `1`. -/
@[simp, grind =]
theorem freeGroupCoordHom_of (k i : ℤ) :
    freeGroupCoordHom k (FreeGroup.of i) = if i = k then Multiplicative.ofAdd 1 else 1 := by
  simp [freeGroupCoordHom_def]

/-- When $i \ne k$, the cyclic subgroup generated by `FreeGroup.of i` lies in the kernel of
`freeGroupCoordHom k`. -/
theorem zpowers_of_le_ker_freeGroupCoordHom {i k : ℤ} (h : i ≠ k) :
    Subgroup.zpowers (FreeGroup.of i) ≤ (freeGroupCoordHom k).ker := by
  rw [Subgroup.zpowers_le, MonoidHom.mem_ker, freeGroupCoordHom_of, ite_eq_right_iff]
  exact fun hik ↦ absurd hik h

/-- Any subgroup $L \le \mathbf{F}(\mathbb{Z})$ contained in the kernel of `freeGroupCoordHom k`
excludes the $k$-th free generator `FreeGroup.of k`. -/
theorem notMem_of_le_ker_freeGroupCoordHom {L : Subgroup (FreeGroup ℤ)} {k : ℤ}
    (hL : L ≤ (freeGroupCoordHom k).ker) : FreeGroup.of k ∉ L := by
  intro hk
  have h1 : freeGroupCoordHom k (FreeGroup.of k) = 1 := hL hk
  simp at h1

/-- The shift automorphism `freeGroupShiftTwo` on `FreeGroup ℤ` is non-identity. -/
theorem freeGroupShiftTwo_ne_refl : freeGroupShiftTwo ≠ MulEquiv.refl (FreeGroup ℤ) := by
  intro h
  have h1 := congrArg
    (fun φ : FreeGroup ℤ ≃* FreeGroup ℤ ↦ freeGroupCoordHom 2 (φ (FreeGroup.of 0))) h
  simp at h1

/-- Concrete core subgroup $E^\sharp = \langle e_0 \rangle \le \mathbf{F}(\mathbb{Z})$. -/
def shiftCoreSubgroup : Subgroup (FreeGroup ℤ) := Subgroup.zpowers (FreeGroup.of 0)

/-- Definitional unfolding of `shiftCoreSubgroup`. -/
lemma shiftCoreSubgroup_def : shiftCoreSubgroup = Subgroup.zpowers (FreeGroup.of (0 : ℤ)) := rfl

/-- Simplification normal form of `shiftCoreSubgroup` as `Subgroup.zpowers (FreeGroup.of 0)`. -/
@[simp, grind =]
theorem shiftCoreSubgroup_eq : shiftCoreSubgroup = Subgroup.zpowers (FreeGroup.of 0) := rfl

/-- Concrete forward subgroup $Y^\sharp = \langle e_0 \rangle \sqcup \langle e_2 \rangle$. -/
def shiftRightSubgroup : Subgroup (FreeGroup ℤ) :=
  Subgroup.zpowers (FreeGroup.of 0) ⊔ Subgroup.zpowers (FreeGroup.of 2)

/-- Definitional unfolding of `shiftRightSubgroup`. -/
theorem shiftRightSubgroup_def :
    shiftRightSubgroup = Subgroup.zpowers (FreeGroup.of 0) ⊔ Subgroup.zpowers (FreeGroup.of 2) :=
  rfl

/-- Concrete backward subgroup $X^\sharp = \langle e_0 \rangle \sqcup \langle e_{-2} \rangle$. -/
def shiftLeftSubgroup : Subgroup (FreeGroup ℤ) :=
  Subgroup.zpowers (FreeGroup.of 0) ⊔ Subgroup.zpowers (FreeGroup.of (-2))

/-- Definitional unfolding of `shiftLeftSubgroup`. -/
theorem shiftLeftSubgroup_def :
    shiftLeftSubgroup = Subgroup.zpowers (FreeGroup.of 0) ⊔ Subgroup.zpowers (FreeGroup.of (-2)) :=
  rfl

/-- Concrete ambient subgroup $Z^\sharp = X^\sharp \sqcup Y^\sharp \le \mathbf{F}(\mathbb{Z})$. -/
def shiftTopSubgroup : Subgroup (FreeGroup ℤ) := shiftLeftSubgroup ⊔ shiftRightSubgroup

/-- Definitional unfolding of `shiftTopSubgroup`. -/
theorem shiftTopSubgroup_def : shiftTopSubgroup = shiftLeftSubgroup ⊔ shiftRightSubgroup := rfl

/-- Concrete subgroup $H = \langle \mathrm{inl}(E^\sharp), t_\psi \rangle$ for `freeGroupShiftTwo`.
-/
def shiftMappingSubgroup : Subgroup (FreeByCyclic (FreeGroup ℤ) freeGroupShiftTwo) :=
  FreeByCyclic.subgroupGeneratedBy freeGroupShiftTwo shiftCoreSubgroup

/-- Definitional unfolding of `shiftMappingSubgroup`. -/
theorem shiftMappingSubgroup_def :
    shiftMappingSubgroup = FreeByCyclic.subgroupGeneratedBy freeGroupShiftTwo shiftCoreSubgroup :=
  rfl

/-- The concrete core subgroup `shiftCoreSubgroup` is strictly larger than $\bot$. -/
theorem bot_lt_shiftCoreSubgroup : ⊥ < shiftCoreSubgroup := by
  rw [bot_lt_iff_ne_bot]
  intro h
  have hmem : FreeGroup.of (0 : ℤ) ∈ (⊥ : Subgroup (FreeGroup ℤ)) :=
    h ▸ Subgroup.mem_zpowers (FreeGroup.of 0)
  rw [Subgroup.mem_bot] at hmem
  have h1 := congrArg (freeGroupCoordHom 0) hmem
  simp at h1

/-- `shiftCoreSubgroup` is a proper subgroup of `shiftLeftSubgroup`. -/
theorem shiftCoreSubgroup_lt_shiftLeftSubgroup : shiftCoreSubgroup < shiftLeftSubgroup := by
  refine lt_of_le_not_ge le_sup_left fun hle ↦ ?_
  have hker : shiftCoreSubgroup ≤ (freeGroupCoordHom (-2)).ker :=
    zpowers_of_le_ker_freeGroupCoordHom (by decide)
  have hmem : FreeGroup.of (-2 : ℤ) ∈ shiftLeftSubgroup :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  exact notMem_of_le_ker_freeGroupCoordHom hker (hle hmem)

/-- `shiftCoreSubgroup` is a proper subgroup of `shiftRightSubgroup`. -/
theorem shiftCoreSubgroup_lt_shiftRightSubgroup : shiftCoreSubgroup < shiftRightSubgroup := by
  refine lt_of_le_not_ge le_sup_left fun hle ↦ ?_
  have hker : shiftCoreSubgroup ≤ (freeGroupCoordHom 2).ker :=
    zpowers_of_le_ker_freeGroupCoordHom (by decide)
  have hmem : FreeGroup.of (2 : ℤ) ∈ shiftRightSubgroup :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  exact notMem_of_le_ker_freeGroupCoordHom hker (hle hmem)

/-- `shiftLeftSubgroup` is a proper subgroup of `shiftTopSubgroup`. -/
theorem shiftLeftSubgroup_lt_shiftTopSubgroup : shiftLeftSubgroup < shiftTopSubgroup := by
  refine lt_of_le_not_ge le_sup_left fun hle ↦ ?_
  have hker : shiftLeftSubgroup ≤ (freeGroupCoordHom 2).ker :=
    sup_le (zpowers_of_le_ker_freeGroupCoordHom (by decide))
      (zpowers_of_le_ker_freeGroupCoordHom (by decide))
  have hmem : FreeGroup.of (2 : ℤ) ∈ shiftTopSubgroup :=
    Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  exact notMem_of_le_ker_freeGroupCoordHom hker (hle hmem)

/-- `shiftRightSubgroup` is a proper subgroup of `shiftTopSubgroup`. -/
theorem shiftRightSubgroup_lt_shiftTopSubgroup : shiftRightSubgroup < shiftTopSubgroup := by
  refine lt_of_le_not_ge le_sup_right fun hle ↦ ?_
  have hker : shiftRightSubgroup ≤ (freeGroupCoordHom (-2)).ker :=
    sup_le (zpowers_of_le_ker_freeGroupCoordHom (by decide))
      (zpowers_of_le_ker_freeGroupCoordHom (by decide))
  have hmem : FreeGroup.of (-2 : ℤ) ∈ shiftTopSubgroup :=
    Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
  exact notMem_of_le_ker_freeGroupCoordHom hker (hle hmem)

/-- `shiftTopSubgroup` is a proper subgroup of `FreeGroup ℤ`. -/
theorem shiftTopSubgroup_lt_top : shiftTopSubgroup < ⊤ := by
  refine lt_of_le_not_ge le_top fun hle ↦ ?_
  have hL : shiftLeftSubgroup ≤ (freeGroupCoordHom 4).ker :=
    sup_le (zpowers_of_le_ker_freeGroupCoordHom (by decide))
      (zpowers_of_le_ker_freeGroupCoordHom (by decide))
  have hR : shiftRightSubgroup ≤ (freeGroupCoordHom 4).ker :=
    sup_le (zpowers_of_le_ker_freeGroupCoordHom (by decide))
      (zpowers_of_le_ker_freeGroupCoordHom (by decide))
  exact notMem_of_le_ker_freeGroupCoordHom (sup_le hL hR) (hle (Subgroup.mem_top (FreeGroup.of 4)))

/-- `shiftMappingSubgroup` is a proper subgroup of `FreeByCyclic` for `freeGroupShiftTwo`. -/
theorem shiftMappingSubgroup_lt_top : shiftMappingSubgroup < ⊤ := by
  refine lt_of_le_not_ge le_top fun hle ↦ ?_
  have horb : FreeByCyclic.orbitSubgroup freeGroupShiftTwo shiftCoreSubgroup ≤
      (freeGroupCoordHom 1).ker := by
    refine iSup_le fun i ↦ ?_
    rw [shiftCoreSubgroup_eq, MonoidHom.map_zpowers]
    simp only [MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_zpow_of, zero_add]
    exact zpowers_of_le_ker_freeGroupCoordHom (by omega)
  have hmem : FreeGroup.of 1 ∈
      shiftMappingSubgroup.comap
        (SemidirectProduct.inl : FreeGroup ℤ →* FreeByCyclic (FreeGroup ℤ) freeGroupShiftTwo) :=
    hle (Subgroup.mem_top _)
  rw [shiftMappingSubgroup_def, FreeByCyclic.comap_inl_subgroupGeneratedBy] at hmem
  exact notMem_of_le_ker_freeGroupCoordHom horb hmem

/-- Nontrivial proper-subgroup witness for `IsPsiBiInvariantSubgroupTriple` on `FreeGroup ℤ`. -/
theorem isPsiBiInvariantSubgroupTriple_shift :
    IsPsiBiInvariantSubgroupTriple freeGroupShiftTwo
      shiftTopSubgroup shiftRightSubgroup shiftLeftSubgroup shiftCoreSubgroup := by
  refine ⟨?_, ?_, rfl⟩
  · rw [isPsiInvariantSubgroupPair_iff, shiftRightSubgroup_def, shiftCoreSubgroup_eq,
      MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_of, zero_add]
  · rw [isPsiInvariantSubgroupPair_iff, shiftLeftSubgroup_def, shiftCoreSubgroup_eq,
      MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, freeGroupShiftTwo_symm_of, zero_sub]

/-- Nontrivial proper-subgroup witness for `IsPsiBiInvariantSubgroupTripleFor` on `FreeGroup ℤ`. -/
theorem isPsiBiInvariantSubgroupTripleFor_shift :
    IsPsiBiInvariantSubgroupTripleFor freeGroupShiftTwo shiftMappingSubgroup
      shiftTopSubgroup shiftRightSubgroup shiftLeftSubgroup shiftCoreSubgroup :=
  ⟨isPsiBiInvariantSubgroupTriple_shift, rfl⟩

/-- Nontrivial proper-subgroup witness for `IsPsiInvariantSubgroupPair` on `FreeGroup ℤ`. -/
theorem isPsiInvariantSubgroupPair_shift :
    IsPsiInvariantSubgroupPair freeGroupShiftTwo shiftTopSubgroup shiftLeftSubgroup :=
  isPsiBiInvariantSubgroupTriple_shift.isPsiInvariantSubgroupPair_right

/-- Nontrivial proper-subgroup witness for `IsPsiInvariantSubgroupPairFor` on `FreeGroup ℤ`. -/
theorem isPsiInvariantSubgroupPairFor_shift :
    IsPsiInvariantSubgroupPairFor freeGroupShiftTwo shiftMappingSubgroup
      shiftTopSubgroup shiftLeftSubgroup :=
  ⟨isPsiInvariantSubgroupPair_shift,
    isPsiBiInvariantSubgroupTriple_shift.subgroupGeneratedBy_eq_left.symm⟩

end ShiftWitnesses

section NonTautologyWitnesses

variable {F : Type*} [Group F] [Nontrivial F]

/-- `IsPsiInvariantSubgroupPair` fails for $(\top, \bot)$ on any nontrivial group $F$. -/
theorem not_isPsiInvariantSubgroupPair_top_bot (ψ : F ≃* F) :
    ¬ IsPsiInvariantSubgroupPair ψ ⊤ ⊥ := by
  intro h
  simp only [isPsiInvariantSubgroupPair_iff, Subgroup.map_bot, bot_sup_eq] at h
  exact top_ne_bot h

/-- `IsPsiInvariantSubgroupPairFor` fails for $(\top, \bot)$ on any nontrivial group $F$. -/
theorem not_isPsiInvariantSubgroupPairFor_top_bot (ψ : F ≃* F) (H : Subgroup (FreeByCyclic F ψ)) :
    ¬ IsPsiInvariantSubgroupPairFor ψ H ⊤ ⊥ :=
  fun h ↦ not_isPsiInvariantSubgroupPair_top_bot ψ h.isPsiInvariant

/-- `IsPsiBiInvariantSubgroupTriple` fails for $(\top, \top, \top, \bot)$ on nontrivial $F$. -/
theorem not_isPsiBiInvariantSubgroupTriple_top_bot (ψ : F ≃* F) :
    ¬ IsPsiBiInvariantSubgroupTriple ψ ⊤ ⊤ ⊤ ⊥ :=
  fun h ↦ not_isPsiInvariantSubgroupPair_top_bot ψ h.right_eq

/-- `IsPsiBiInvariantSubgroupTripleFor` fails for $(\top, \top, \top, \bot)$ on nontrivial $F$. -/
theorem not_isPsiBiInvariantSubgroupTripleFor_top_bot (ψ : F ≃* F)
    (H : Subgroup (FreeByCyclic F ψ)) : ¬ IsPsiBiInvariantSubgroupTripleFor ψ H ⊤ ⊤ ⊤ ⊥ :=
  fun h ↦ not_isPsiBiInvariantSubgroupTriple_top_bot ψ h.isPsiBiInvariant

end NonTautologyWitnesses
