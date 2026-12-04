module

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.Quotient.Hopfian

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Functoriality of Finite Residuals, Automorphism Groups, and Extension Criteria

This module develops cross-universe functoriality of the finite residual `Group.finiteResidual`
(extending `PaperLib.GroupTheory.MarkedGroup.Orderable` and reusing permanence lemmas from
`PaperLib.GroupTheory.Quotient.Hopfian`), proves that the automorphism group of every finitely
generated abelian group is residually finite via congruence reduction modulo `m`-th powers /
multiples, and establishes exact finite-residual identification and non-residual-finiteness transfer
criteria for group extensions together with `[Nontrivial]` positive and negative witnesses.

## Main declarations

- **Cross-universe functoriality and finite-target characterization**:
  `Group.finiteResidual_le_comap`, `Group.map_finiteResidual_le`, `Group.mem_finiteResidual_map`,
  `Group.instCharacteristicFiniteResidual`, `MulEquiv.map_finiteResidual`,
  `Group.finiteResidual_le_ker_of_residuallyFinite`, `Group.map_eq_one_of_mem_finiteResidual`,
  `Group.mem_finiteResidual_iff_forall_finite`, `Group.residuallyFinite_iff_forall_ne_one_univ`.
- **Automorphism groups of finitely generated abelian groups**:
  `Subgroup.characteristic_range_powMonoidHom`,
  `AddSubgroup.characteristic_range_nsmulAddMonoidHom`,
  `MulAut.modPowHom`, `AddAut.modNsmulHom`, `MulAut.modPowHom_mk`, `AddAut.modNsmulHom_mk`,
  `MulAut.mem_ker_modPowHom_iff`, `AddAut.mem_ker_modNsmulHom_iff`,
  `AddSubgroup.iInf_range_nsmulAddMonoidHom_eq_bot`, `Subgroup.iInf_range_powMonoidHom_eq_bot`,
  `MulAut.instResiduallyFinite`, `AddAut.instResiduallyFinite`,
  `AddAut.residuallyFinite_of_moduleFinite`, `Group.ResiduallyFinite.of_injective_mulAut`,
  `AddGroup.ResiduallyFinite.of_injective_addAut`, `Group.ResiduallyFinite.of_injective_addAut`,
  `Group.ResiduallyFinite.of_faithfulDistribMulAction`.
- **Extension finite-residual transfer and non-residual-finiteness criteria**:
  `Group.finiteResidual_eq_ker_of_ker_le`, `Group.finiteResidual_eq_ker_of_map_le`,
  `Group.not_residuallyFinite_iff_finiteResidual_ne_bot`,
  `Group.not_residuallyFinite_iff_exists_mem_finiteResidual_ne_one`,
  `Group.not_residuallyFinite_of_ker_ne_bot_of_le_finiteResidual`,
  `Group.not_residuallyFinite_of_map_finiteResidual`,
  `Group.not_residuallyFinite_of_ker_ne_bot_of_map_le`,
  `Group.finiteResidual_eq_top_of_radicable`.
- **`[Nontrivial]` witnesses**:
  `AddAut.nontrivial_int_prod_int`, `AddAut.residuallyFinite_int_prod_int`,
  `Group.residuallyFinite_multiplicative_addAut_int_prod_int`,
  `Group.finiteResidual_multiplicative_rat`,
  `Group.finiteResidual_multiplicative_rat_prod_int`,
  `Group.not_residuallyFinite_multiplicative_rat_prod_int`.
-/

public section

/-! ### Cross-Universe Functoriality and Finite-Target Characterization -/

namespace Group

section Functoriality

variable {G H : Type*} [Group G] [Group H]

/-- Every group homomorphism `φ : G →* H` pulls back `Group.finiteResidual H` to a subgroup
containing `Group.finiteResidual G`. -/
theorem finiteResidual_le_comap (φ : G →* H) :
    finiteResidual G ≤ (finiteResidual H).comap φ := by
  intro g hg
  rw [Subgroup.mem_comap, finiteResidual_def, Subgroup.mem_iInf]
  rw [finiteResidual_def, Subgroup.mem_iInf] at hg
  exact fun K ↦ hg (K.comap φ)

/-- Functoriality of `Group.finiteResidual`: any group homomorphism `φ : G →* H` maps
`Group.finiteResidual G` into `Group.finiteResidual H`. -/
theorem map_finiteResidual_le (φ : G →* H) :
    (finiteResidual G).map φ ≤ finiteResidual H :=
  Subgroup.map_le_iff_le_comap.mpr (finiteResidual_le_comap φ)

/-- Elementwise functoriality of `Group.finiteResidual`: if `g ∈ finiteResidual G`, then
`φ g ∈ finiteResidual H` for every group homomorphism `φ : G →* H`. -/
theorem mem_finiteResidual_map (φ : G →* H) {g : G} (hg : g ∈ finiteResidual G) :
    φ g ∈ finiteResidual H :=
  finiteResidual_le_comap φ hg

/-- Group isomorphisms map the finite residual onto the finite residual. -/
@[simp]
theorem _root_.MulEquiv.map_finiteResidual (e : G ≃* H) :
    (finiteResidual G).map (e : G →* H) = finiteResidual H := by
  refine le_antisymm (map_finiteResidual_le (e : G →* H)) fun h hh ↦ ?_
  exact ⟨e.symm h, mem_finiteResidual_map (e.symm : H →* G) hh, e.apply_symm_apply h⟩

/-- Every group homomorphism `φ : G →* Q` into a residually finite group `Q` vanishes on
`Group.finiteResidual G`. -/
theorem finiteResidual_le_ker_of_residuallyFinite [ResiduallyFinite H] (φ : G →* H) :
    finiteResidual G ≤ φ.ker := fun g hg ↦ by
  have hmem : φ g ∈ finiteResidual H := mem_finiteResidual_map φ hg
  simpa [finiteResidual_eq_bot_iff.mpr inferInstance] using hmem

/-- Elementwise vanishing of homomorphisms into residually finite groups on
`Group.finiteResidual G`. -/
theorem map_eq_one_of_mem_finiteResidual [ResiduallyFinite H] (φ : G →* H) {g : G}
    (hg : g ∈ finiteResidual G) : φ g = 1 :=
  finiteResidual_le_ker_of_residuallyFinite φ hg

end Functoriality

/-- The finite residual of any group `G` is a characteristic subgroup. -/
instance instCharacteristicFiniteResidual (G : Type*) [Group G] :
    (finiteResidual G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun φ ↦ map_finiteResidual_le (φ : G →* G)

/-- Cross-universe characterization of `Group.finiteResidual G`: an element `g : G` belongs to
`Group.finiteResidual G` if and only if every homomorphism from `G` into a finite group in an
arbitrary universe `v` annihilates `g`. -/
theorem mem_finiteResidual_iff_forall_finite.{u, v} {G : Type u} [Group G] {g : G} :
    g ∈ finiteResidual G ↔
      ∀ (H : Type v) [Group H] [Finite H] (φ : G →* H), φ g = 1 := by
  refine ⟨fun hg H _ _ φ ↦ map_eq_one_of_mem_finiteResidual φ hg, fun h ↦ ?_⟩
  rw [mem_finiteResidual_iff]
  intro Q _ _ φ
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin Q
  have : Small.{v} Q := ⟨ULift.{v} (Fin n), ⟨eFin.trans Equiv.ulift.symm⟩⟩
  have : Finite (Shrink.{v} Q) := Finite.of_equiv Q (equivShrink.{v} Q)
  let e : Q ≃* Shrink.{v} Q := { equivShrink.{v} Q with map_mul' := equivShrink_mul }
  have hkill : e (φ g) = 1 := h (Shrink.{v} Q) (e.toMonoidHom.comp φ)
  exact e.injective (hkill.trans (map_one e).symm)

/-- Cross-universe separation criterion for residual finiteness: `G` is residually finite if and
only if every non-identity element survives under some homomorphism into a finite group in an
arbitrary universe `v`. -/
theorem residuallyFinite_iff_forall_ne_one_univ.{u, v} {G : Type u} [Group G] :
    ResiduallyFinite G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (Q : Type v) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), φ g ≠ 1 := by
  refine ⟨fun hRF g hg ↦ ?_, fun h ↦ residuallyFinite_of_forall_exists_finite_monoidHom h⟩
  have hnot : g ∉ finiteResidual G := by simp [finiteResidual_eq_bot_iff.mpr hRF, hg]
  rw [mem_finiteResidual_iff_forall_finite.{u, v}] at hnot
  push Not at hnot
  rcases hnot with ⟨Q, hGr, hFin, φ, hne⟩
  exact ⟨Q, hGr, hFin, φ, hne⟩

end Group

/-! ### Automorphism Groups of Finitely Generated Abelian Groups -/

namespace Subgroup

/-- For any commutative group `G` and `m : ℕ`, the `m`-th power subgroup `(powMonoidHom m).range`
is characteristic in `G`. -/
@[to_additive
  /-- For any additive commutative group `A` and `m : ℕ`, the `m`-multiple subgroup
  `(nsmulAddMonoidHom m).range` is characteristic in `A`. -/]
instance characteristic_range_powMonoidHom (G : Type*) [CommGroup G] (m : ℕ) :
    (powMonoidHom (α := G) m).range.Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun φ y hy ↦ by
    rcases hy with ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨φ x, by simp⟩

end Subgroup

namespace MulAut

section ModPow

variable (G : Type*) [CommGroup G]

/-- Congruence reduction of automorphisms of a commutative group `G` modulo the characteristic
`m`-th power subgroup `(powMonoidHom m).range`. -/
@[to_additive AddAut.modNsmulHom
  /-- Congruence reduction of automorphisms of an additive commutative group `A` modulo the
  characteristic `m`-multiple subgroup `(nsmulAddMonoidHom m).range`. -/]
def modPowHom (m : ℕ) :
    MulAut G →* MulAut (G ⧸ (powMonoidHom (α := G) m).range) where
  toFun φ := QuotientGroup.congr _ _ φ
    (φ.toMonoidHom_eq_coe ▸ Subgroup.characteristic_iff_map_eq.mp inferInstance φ)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl
  map_mul' φ ψ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl

/-- Explicit unfolding of `MulAut.modPowHom`. -/
@[to_additive AddAut.modNsmulHom_def /-- Explicit unfolding of `AddAut.modNsmulHom`. -/]
theorem modPowHom_def (m : ℕ) (φ : MulAut G) :
    modPowHom G m φ = QuotientGroup.congr _ _ φ
      (φ.toMonoidHom_eq_coe ▸ Subgroup.characteristic_iff_map_eq.mp inferInstance φ) :=
  (rfl)

/-- `MulAut.modPowHom G m φ` acts on cosets by applying `φ` to representatives. -/
@[to_additive (attr := simp, grind =) AddAut.modNsmulHom_mk
  /-- `AddAut.modNsmulHom A m φ` acts on cosets by applying `φ` to representatives. -/]
theorem modPowHom_mk (m : ℕ) (φ : MulAut G) (g : G) :
    modPowHom G m φ (QuotientGroup.mk g) = QuotientGroup.mk (φ g) :=
  (rfl)

end ModPow

/-- An automorphism `φ : MulAut G` lies in the kernel of `MulAut.modPowHom G m` if and only if it
fixes every coset modulo `(powMonoidHom m).range`. -/
@[to_additive AddAut.mem_ker_modNsmulHom_iff
  /-- An automorphism `φ : AddAut A` lies in the kernel of `AddAut.modNsmulHom A m` if and only if
  it fixes every coset modulo `(nsmulAddMonoidHom m).range`. -/]
theorem mem_ker_modPowHom_iff {G : Type*} [CommGroup G] {m : ℕ} {φ : MulAut G} :
    φ ∈ (modPowHom G m).ker ↔
      ∀ g : G, (QuotientGroup.mk (φ g) : G ⧸ (powMonoidHom (α := G) m).range) =
        QuotientGroup.mk g := by
  simp [MulEquiv.ext_iff, QuotientGroup.forall_mk]

end MulAut

namespace AddSubgroup

/-- In any finitely generated additive commutative group `A`, the intersection of all positive
multiple subgroups `(nsmulAddMonoidHom m).range` (`0 < m`) is trivial. -/
theorem iInf_range_nsmulAddMonoidHom_eq_bot (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    ⨅ (m : ℕ) (_ : 0 < m), (nsmulAddMonoidHom (α := A) m).range = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro a ha
  rw [mem_bot]
  obtain ⟨n, ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have hNeZero : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦
    ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hFinT : Finite (DirectSum ι fun i ↦ ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hdiv : ∀ m : ℕ, 0 < m → ∃ b : A, m • b = a := fun m hm ↦ by
    rw [mem_iInf] at ha
    have ham := mem_iInf.mp (ha m) hm
    simpa [AddMonoidHom.mem_range] using ham
  have hfst : (φ a).1 = 0 := by
    ext k
    by_contra hk
    let m : ℕ := ((φ a).1 k).natAbs + 1
    obtain ⟨b, hb⟩ := hdiv m (Nat.succ_pos _)
    have hEq : m • (φ b).1 k = (φ a).1 k := by
      have h1 := congrArg (fun x ↦ x.1 k) (congrArg φ hb)
      simpa [map_nsmul] using h1
    have hdvd : (m : ℤ) ∣ (φ a).1 k := ⟨(φ b).1 k, by rw [← hEq, nsmul_eq_mul]⟩
    have hle : m ≤ ((φ a).1 k).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natCast_dvd.mp hdvd)
    omega
  have hsnd : (φ a).2 = 0 := by
    let m : ℕ := Nat.card (DirectSum ι fun i ↦ ZMod (p i ^ e i))
    obtain ⟨b, hb⟩ := hdiv m Nat.card_pos
    have hEq : m • (φ b).2 = (φ a).2 := by
      have h2 := congrArg Prod.snd (congrArg φ hb)
      simpa [map_nsmul] using h2
    rw [← hEq]
    exact card_nsmul_eq_zero'
  exact φ.injective (by rw [map_zero]; exact Prod.ext hfst hsnd)

end AddSubgroup

namespace Subgroup

/-- In any finitely generated commutative group `G`, the intersection of all positive power
subgroups `(powMonoidHom m).range` (`0 < m`) is trivial. -/
@[to_additive existing]
theorem iInf_range_powMonoidHom_eq_bot (G : Type*) [CommGroup G] [Group.FG G] :
    ⨅ (m : ℕ) (_ : 0 < m), (powMonoidHom (α := G) m).range = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_bot]
  have : AddGroup.FG (Additive G) := GroupFG.iff_add_fg.mp inferInstance
  have hmem : Additive.ofMul g ∈
      ⨅ (m : ℕ) (_ : 0 < m), (nsmulAddMonoidHom (α := Additive G) m).range := by
    rw [AddSubgroup.mem_iInf]
    intro m
    rw [AddSubgroup.mem_iInf]
    intro hm
    rw [mem_iInf] at hg
    obtain ⟨y, hy⟩ := mem_iInf.mp (hg m) hm
    exact ⟨Additive.ofMul y, by simpa using congrArg Additive.ofMul hy⟩
  rw [AddSubgroup.iInf_range_nsmulAddMonoidHom_eq_bot (Additive G), AddSubgroup.mem_bot] at hmem
  exact Additive.ofMul.injective hmem

end Subgroup

namespace MulAut

/-- The automorphism group `MulAut G` of any finitely generated commutative group `G` is residually
finite. -/
@[to_additive
  /-- The automorphism group `AddAut A` of any finitely generated additive commutative group `A` is
  residually finite. -/]
instance instResiduallyFinite (G : Type*) [CommGroup G] [Group.FG G] :
    Group.ResiduallyFinite (MulAut G) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun φ hφ ↦ ?_
  have hne : ∃ g : G, φ g ≠ g := by
    by_contra h
    push Not at h
    exact hφ (MulEquiv.ext h)
  obtain ⟨g, hg⟩ := hne
  have hdiv_ne : φ g * g⁻¹ ≠ 1 := fun h ↦ hg (mul_inv_eq_one.mp h)
  have hnotmem : φ g * g⁻¹ ∉ ⨅ (m : ℕ) (_ : 0 < m), (powMonoidHom (α := G) m).range := by
    rw [Subgroup.iInf_range_powMonoidHom_eq_bot G, Subgroup.mem_bot]
    exact hdiv_ne
  rw [Subgroup.mem_iInf] at hnotmem
  push Not at hnotmem
  obtain ⟨m, hm⟩ := hnotmem
  rw [Subgroup.mem_iInf] at hm
  push Not at hm
  obtain ⟨hmpos, hmg⟩ := hm
  have hFI : (powMonoidHom (α := G) m).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg G hmpos.ne'
  have hFinQ : Finite (G ⧸ (powMonoidHom (α := G) m).range) :=
    Subgroup.finite_quotient_of_finiteIndex
  have hFinAut : Finite (MulAut (G ⧸ (powMonoidHom (α := G) m).range)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  refine ⟨MulAut (G ⧸ (powMonoidHom (α := G) m).range), inferInstance, hFinAut, modPowHom G m,
    fun htriv ↦ hmg ?_⟩
  have hmk : (QuotientGroup.mk (φ g) : G ⧸ (powMonoidHom (α := G) m).range) =
      QuotientGroup.mk g := by
    have h1 := congrArg (fun ψ : MulAut (G ⧸ (powMonoidHom (α := G) m).range) ↦
      ψ (QuotientGroup.mk g)) htriv
    simpa [modPowHom_mk] using h1
  have hq : QuotientGroup.mk (φ g * g⁻¹) = (1 : G ⧸ (powMonoidHom (α := G) m).range) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk, mul_inv_cancel]
  exact (QuotientGroup.eq_one_iff _).mp hq

end MulAut

namespace AddAut

/-- The automorphism group `AddAut A` of any finitely generated `ℤ`-module `A` is residually
finite. -/
theorem residuallyFinite_of_moduleFinite (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    AddGroup.ResiduallyFinite (AddAut A) :=
  have : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  inferInstance

end AddAut

namespace Group.ResiduallyFinite

/-- Any group embedding into `MulAut A` for a finitely generated commutative group `A` is residually
finite. -/
@[to_additive
  /-- Any additive group embedding into `AddAut A` for a finitely generated additive commutative
  group `A` is residually finite. -/]
theorem of_injective_mulAut {G A : Type*} [Group G] [CommGroup A] [Group.FG A]
    {φ : G →* MulAut A} (hφ : Function.Injective φ) : Group.ResiduallyFinite G :=
  Group.ResiduallyFinite.of_injective hφ

/-- Any group embedding into `Multiplicative (AddAut A)` for a finitely generated additive
commutative group `A` is residually finite. -/
theorem of_injective_addAut {G A : Type*} [Group G] [AddCommGroup A] [AddGroup.FG A]
    {φ : G →* Multiplicative (AddAut A)} (hφ : Function.Injective φ) :
    Group.ResiduallyFinite G :=
  Group.ResiduallyFinite.of_injective hφ

/-- Any group acting faithfully by additive automorphisms on a finitely generated additive
commutative group `A` is residually finite. -/
theorem of_faithfulDistribMulAction {G A : Type*} [Group G] [AddCommGroup A]
    [AddGroup.FG A] [DistribMulAction G A] [FaithfulSMul G A] :
    Group.ResiduallyFinite G := by
  refine of_injective_addAut (φ := DistribMulAction.toAddAut G A) fun g₁ g₂ h ↦ ?_
  apply eq_of_smul_eq_smul (α := A)
  intro a
  exact DFunLike.congr_fun (congrArg Multiplicative.toAdd h) a

end Group.ResiduallyFinite

/-! ### Extension Finite-Residual Transfer and Non-Residual-Finiteness Criteria -/

namespace Group

section Extensions

variable {E' E Q : Type*} [Group E'] [Group E] [Group Q]

/-- If `p : E →* Q` maps into a residually finite group `Q` and `p.ker ≤ finiteResidual E`, then
`finiteResidual E = p.ker`. -/
theorem finiteResidual_eq_ker_of_ker_le [ResiduallyFinite Q] (p : E →* Q)
    (hker : p.ker ≤ finiteResidual E) : finiteResidual E = p.ker :=
  le_antisymm (finiteResidual_le_ker_of_residuallyFinite p) hker

/-- Extension finite-residual transfer: if `p : E →* Q` maps into a residually finite group `Q`
and a homomorphism `f : E' →* E` maps a subgroup `K' ≤ finiteResidual E'` over `p.ker`, then
`finiteResidual E = p.ker`. -/
theorem finiteResidual_eq_ker_of_map_le [ResiduallyFinite Q] (p : E →* Q) (f : E' →* E)
    {K' : Subgroup E'} (hK' : K' ≤ finiteResidual E') (hker : p.ker ≤ K'.map f) :
    finiteResidual E = p.ker :=
  finiteResidual_eq_ker_of_ker_le p <|
    hker.trans ((Subgroup.map_mono hK').trans (map_finiteResidual_le f))

/-- A group `G` fails residual finiteness if and only if `finiteResidual G ≠ ⊥`. -/
theorem not_residuallyFinite_iff_finiteResidual_ne_bot {G : Type*} [Group G] :
    ¬ ResiduallyFinite G ↔ finiteResidual G ≠ ⊥ := by
  rw [← finiteResidual_eq_bot_iff]

/-- A group `G` fails residual finiteness if and only if `finiteResidual G` contains a non-identity
element. -/
theorem not_residuallyFinite_iff_exists_mem_finiteResidual_ne_one {G : Type*} [Group G] :
    ¬ ResiduallyFinite G ↔ ∃ x ∈ finiteResidual G, x ≠ 1 := by
  rw [not_residuallyFinite_iff_finiteResidual_ne_bot, Subgroup.ne_bot_iff_exists_ne_one]
  exact ⟨fun ⟨⟨x, hx⟩, hne⟩ ↦ ⟨x, hx, fun h ↦ hne (Subtype.ext h)⟩,
    fun ⟨x, hx, hne⟩ ↦ ⟨⟨x, hx⟩, fun h ↦ hne (congrArg Subtype.val h)⟩⟩

/-- If `p : E →* Q` has nontrivial kernel contained in `finiteResidual E`, then `E` is not
residually finite. -/
theorem not_residuallyFinite_of_ker_ne_bot_of_le_finiteResidual (p : E →* Q)
    (hker : p.ker ≤ finiteResidual E) (hne : p.ker ≠ ⊥) : ¬ ResiduallyFinite E :=
  not_residuallyFinite_iff_finiteResidual_ne_bot.mpr fun hbot ↦
    hne (le_bot_iff.mp (hker.trans hbot.le))

/-- If a homomorphism `f : E' →* E` maps an element `x ∈ finiteResidual E'` to a non-identity
element of `E`, then `E` is not residually finite. -/
theorem not_residuallyFinite_of_map_finiteResidual (f : E' →* E) {x : E'}
    (hx : x ∈ finiteResidual E') (hfx : f x ≠ 1) : ¬ ResiduallyFinite E :=
  not_residuallyFinite_iff_exists_mem_finiteResidual_ne_one.mpr
    ⟨f x, mem_finiteResidual_map f hx, hfx⟩

/-- If `p : E →* Q` has nontrivial kernel covered by `K'.map f` for some `f : E' →* E` and
`K' ≤ finiteResidual E'`, then `E` is not residually finite. -/
theorem not_residuallyFinite_of_ker_ne_bot_of_map_le (p : E →* Q) (f : E' →* E)
    {K' : Subgroup E'} (hK' : K' ≤ finiteResidual E') (hker : p.ker ≤ K'.map f)
    (hne : p.ker ≠ ⊥) : ¬ ResiduallyFinite E :=
  not_residuallyFinite_of_ker_ne_bot_of_le_finiteResidual p
    (hker.trans ((Subgroup.map_mono hK').trans (map_finiteResidual_le f))) hne

/-- Every radicable group (one in which every element admits `n`-th roots for all `n > 0`) has
`finiteResidual G = ⊤`. -/
theorem finiteResidual_eq_top_of_radicable {G : Type*} [Group G]
    (hrad : ∀ n : ℕ, 0 < n → ∀ g : G, ∃ h : G, h ^ n = g) : finiteResidual G = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_finiteResidual_iff]
  intro H _ _ φ
  obtain ⟨h, hh⟩ := hrad (Nat.card H) Nat.card_pos g
  rw [← hh, map_pow, pow_card_eq_one']

end Extensions

end Group

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

namespace AddAut

/-- The automorphism group `AddAut (ℤ × ℤ)` is nontrivial (witnessed by coordinate swap). -/
theorem nontrivial_int_prod_int : Nontrivial (AddAut (ℤ × ℤ)) := by
  refine ⟨⟨(AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ), 0, fun h ↦ ?_⟩⟩
  have h1 := DFunLike.congr_fun h ((1 : ℤ), (0 : ℤ))
  exact zero_ne_one (congrArg Prod.fst h1)

/-- The nontrivial automorphism group `AddAut (ℤ × ℤ)` is residually finite. -/
theorem residuallyFinite_int_prod_int : AddGroup.ResiduallyFinite (AddAut (ℤ × ℤ)) :=
  have : AddGroup.FG (ℤ × ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  inferInstance

end AddAut

namespace Group

/-- The nontrivial multiplicative automorphism group `Multiplicative (AddAut (ℤ × ℤ))` is
residually finite. -/
theorem residuallyFinite_multiplicative_addAut_int_prod_int :
    ResiduallyFinite (Multiplicative (AddAut (ℤ × ℤ))) :=
  have : AddGroup.ResiduallyFinite (AddAut (ℤ × ℤ)) := AddAut.residuallyFinite_int_prod_int
  inferInstance

/-- The finite residual of the divisible group `Multiplicative ℚ` is the whole group `⊤`. -/
theorem finiteResidual_multiplicative_rat : finiteResidual (Multiplicative ℚ) = ⊤ :=
  finiteResidual_eq_top_of_radicable fun n hn g ↦
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd g / n), by
      apply Multiplicative.toAdd.injective
      simpa using mul_div_cancel₀ (Multiplicative.toAdd g) (Nat.cast_ne_zero.mpr hn.ne')⟩

/-- In the nontrivial product extension `Multiplicative ℚ × Multiplicative ℤ` projecting onto
the residually finite group `Multiplicative ℤ`, the finite residual equals the exact kernel of the
second projection. -/
theorem finiteResidual_multiplicative_rat_prod_int :
    finiteResidual (Multiplicative ℚ × Multiplicative ℤ) =
      (MonoidHom.snd (Multiplicative ℚ) (Multiplicative ℤ)).ker := by
  refine finiteResidual_eq_ker_of_map_le (MonoidHom.snd (Multiplicative ℚ) (Multiplicative ℤ))
    (MonoidHom.inl (Multiplicative ℚ) (Multiplicative ℤ))
    (K' := ⊤) (finiteResidual_multiplicative_rat.symm.le) ?_
  rintro ⟨q, z⟩ hz
  have hz' : z = 1 := hz
  exact ⟨q, Subgroup.mem_top q, Prod.ext rfl hz'.symm⟩

/-- The nontrivial extension `Multiplicative ℚ × Multiplicative ℤ` is not residually finite. -/
theorem not_residuallyFinite_multiplicative_rat_prod_int :
    ¬ ResiduallyFinite (Multiplicative ℚ × Multiplicative ℤ) := by
  refine not_residuallyFinite_of_ker_ne_bot_of_le_finiteResidual
    (MonoidHom.snd (Multiplicative ℚ) (Multiplicative ℤ))
    finiteResidual_multiplicative_rat_prod_int.ge ?_
  rw [Subgroup.ne_bot_iff_exists_ne_one]
  refine ⟨⟨(Multiplicative.ofAdd (1 : ℚ), 1), rfl⟩, fun h ↦ ?_⟩
  have h1 : Multiplicative.ofAdd (1 : ℚ) = 1 := congrArg (fun x ↦ x.1.1) h
  exact one_ne_zero (congrArg Multiplicative.toAdd h1)

end Group
