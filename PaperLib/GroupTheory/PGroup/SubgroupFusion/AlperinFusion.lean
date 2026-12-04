module

public import PaperLib.GroupTheory.PGroup.SubgroupFusion.Saturated
public import PaperLib.GroupTheory.Finite.Fitting

import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Alperin's Fusion Theorem and Burnside's Fusion Theorem

This module develops $\mathcal{F}$-radical subgroups, the morphism generation closure
`PaperLib.SubgroupFusion.IsGeneratedBy`, Alperin's Fusion Theorem (essential and centric--radical
forms), and Burnside's Fusion Theorem for saturated fusion systems on abelian $p$-groups, all
proved under standard Lean axioms.

## Main declarations

- `PaperLib.HasStronglyPEmbeddedSubgroup.pCore_eq_bot`: any finite group with a strongly
  $p$-embedded subgroup has trivial $p$-core $O_p(H) = 1$.
- `PaperLib.SubgroupFusion.IsRadical`, `PaperLib.SubgroupFusion.isRadical_def`,
  `PaperLib.SubgroupFusion.isRadical_iff`, `PaperLib.SubgroupFusion.IsRadical.of_isConjugate`,
  `PaperLib.SubgroupFusion.IsRadical.congr`, `PaperLib.SubgroupFusion.IsSaturated.isRadical_top`,
  `PaperLib.SubgroupFusion.IsEssential.isCentric`,
  `PaperLib.SubgroupFusion.IsEssential.isFullyNormalized`,
  `PaperLib.SubgroupFusion.IsEssential.isRadical`:
  $\mathcal{F}$-radical subgroups and the implication essential $\implies$ centric and radical.
- `PaperLib.SubgroupFusion.IsGeneratedBy`, `PaperLib.SubgroupFusion.IsEssentialGenerated`,
  `PaperLib.SubgroupFusion.IsCentricRadicalGenerated` and structural closure lemmas (`hom`,
  `mono`, `of_le_of_coe_eq`, `restrict`, `inclusion`, `id`, `codRestrict`, `range`, `iso_symm`,
  `rangeInv`, `congr`).
- `PaperLib.SubgroupFusion.IsSaturated.isEssentialGenerated`,
  `PaperLib.SubgroupFusion.IsSaturated.isCentricRadicalGenerated`:
  Alperin's Fusion Theorem (essential and Alperin--Goldschmidt centric--radical forms).
- `PaperLib.SubgroupFusion.not_isEssential_of_isMulCommutative`,
  `PaperLib.SubgroupFusion.IsSaturated.exists_hom_top_of_isMulCommutative`,
  `PaperLib.SubgroupFusion.burnside_fusion_sylow_hom`,
  `PaperLib.SubgroupFusion.burnside_fusion_sylow_mem`:
  Burnside's Fusion Theorem for saturated fusion systems on abelian $p$-groups and finite groups
  with abelian Sylow $p$-subgroups.
- Internal positive and negative `[Nontrivial]` witnesses on `alternatingGroup (Fin 4)`,
  `Equiv.Perm (Fin 4)`, `Multiplicative (ZMod 4)`, and
  `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`.

## References

- J. L. Alperin, *Sylow intersections and fusion*, J. Algebra 6 (1967), 222–241,
  doi:10.1016/0021-8693(67)90005-1.
- M. Aschbacher, R. Kessar, and B. Oliver, *Fusion Systems in Algebra and Topology*,
  Cambridge Univ. Press, 2011, doi:10.1017/cbo9781139003841.
- D. A. Craven, *The Theory of Fusion Systems*, Cambridge Univ. Press, 2011,
  doi:10.1017/cbo9780511794506.
- D. M. Goldschmidt, *A conjugation family for finite groups*, J. Algebra 16 (1970), 138–142,
  doi:10.1016/0021-8693(70)90046-3.
-/

public section

open scoped Pointwise

universe u v w

namespace PaperLib

/-! ### Strongly $p$-Embedded Subgroups Have Trivial $p$-Core -/

namespace HasStronglyPEmbeddedSubgroup

private lemma prime_dvd_natCard_of_isPGroup_of_ne_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] {N : _root_.Subgroup G} (hN : IsPGroup p N) (hne : N ≠ ⊥) : p ∣ Nat.card N := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := N)).mp hN
  cases k with
  | zero => rw [pow_zero] at hk; exact absurd (_root_.Subgroup.card_eq_one.mp hk) hne
  | succ m => rw [hk]; exact dvd_pow_self p (Nat.succ_ne_zero m)

/-- If a finite group `H` possesses a strongly `p`-embedded subgroup, then its `p`-core
$O_p(H)$ is trivial. -/
theorem pCore_eq_bot {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Finite H]
    (h : HasStronglyPEmbeddedSubgroup p H) : _root_.Subgroup.pCore p H = ⊥ := by
  classical
  obtain ⟨M, hMlt, hdvdM, hsep⟩ := (hasStronglyPEmbeddedSubgroup_iff_of_finite p H).mp h
  have : Fintype H := Fintype.ofFinite H
  have : Fintype M := Fintype.ofFinite M
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow p M))
  have hdvdQ₀ : p ∣ Nat.card Q₀ := by
    have hmul := _root_.Subgroup.card_mul_index (Q₀ : _root_.Subgroup M)
    have hp : p ∣ Nat.card Q₀ * (Q₀ : _root_.Subgroup M).index := hmul.symm ▸ hdvdM
    exact ((Nat.Prime.dvd_mul Fact.out).mp hp).resolve_right (Sylow.not_dvd_index Q₀)
  let R : _root_.Subgroup H := (Q₀ : _root_.Subgroup M).map M.subtype
  have hRM : R ≤ M := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hRp : IsPGroup p R := Q₀.isPGroup.map M.subtype
  have hdvdR : p ∣ Nat.card R := by
    have hbij : Function.Bijective (fun y : Q₀ ↦ (⟨(y.1 : H), ⟨y.1, y.2, rfl⟩⟩ : R)) :=
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : R ↦ z.1) hab)),
      fun ⟨_, hx⟩ ↦ by obtain ⟨y, hy, rfl⟩ := _root_.Subgroup.mem_map.mp hx; exact ⟨⟨y, hy⟩, rfl⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm ▸ hdvdQ₀
  obtain ⟨S, hRS⟩ := hRp.exists_le_sylow
  have hSM : (S : _root_.Subgroup H) ≤ M := by
    let U : _root_.Subgroup S := M.subgroupOf (S : _root_.Subgroup H)
    by_contra hnot
    have hUlt : U < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hnot fun s hs ↦
      (htop ▸ _root_.Subgroup.mem_top (⟨s, hs⟩ : S) : (⟨s, hs⟩ : S) ∈ U)
    have : Group.IsNilpotent S := S.isPGroup.isNilpotent
    obtain ⟨x, hxN, hxU⟩ :=
      IsConcreteLE.exists_of_lt (Group.normalizerCondition_of_isNilpotent U hUlt)
    have hle : R ≤ M ⊓ (MulAut.conj (x : H) • M) := fun r hr ↦
      _root_.Subgroup.mem_inf.mpr ⟨hRM hr,
        _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
        have hrU : (⟨r, hRS hr⟩ : S) ∈ U := hRM hr
        have hconjU : x⁻¹ * ⟨r, hRS hr⟩ * x ∈ U := by
          have hmem := _root_.Subgroup.mem_normalizer_iff.mp hxN (x⁻¹ * ⟨r, hRS hr⟩ * x)
          have h1 : x * (x⁻¹ * ⟨r, hRS hr⟩ * x) * x⁻¹ ∈ U := by simpa [mul_assoc] using hrU
          exact hmem.mpr h1
        exact hconjU)⟩
    exact hsep (x : H) hxU (dvd_trans hdvdR (_root_.Subgroup.card_dvd_of_le hle))
  have hpCore_le_M : _root_.Subgroup.pCore p H ≤ M :=
    le_trans (_root_.Subgroup.pCore_eq_iInf_sylow (p := p) (G := H) ▸ iInf_le _ S) hSM
  obtain ⟨g, _, hgM⟩ := IsConcreteLE.exists_of_lt hMlt
  have hpCore_le_inf : _root_.Subgroup.pCore p H ≤ M ⊓ (MulAut.conj g • M) := fun x hx ↦
    _root_.Subgroup.mem_inf.mpr ⟨hpCore_le_M hx,
      _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
        (hpCore_le_M (_root_.Subgroup.Normal.conj_mem'
          (_root_.Subgroup.instNormalPCore p (G := H)) x hx g))⟩
  by_contra hne
  exact hsep g hgM (dvd_trans
    (prime_dvd_natCard_of_isPGroup_of_ne_bot (_root_.Subgroup.isPGroup_pCore p H) hne)
    (_root_.Subgroup.card_dvd_of_le hpCore_le_inf))

end HasStronglyPEmbeddedSubgroup

namespace SubgroupFusion

/-! ### $\mathcal{F}$-Radical Subgroups -/

section Radical

variable {P : Type u} [Group P]

/-- A subgroup `Q ≤ P` is `ℱ`-radical (at `p`) if $O_p(\mathrm{Out}_{\mathcal{F}}(Q)) = 1$. -/
@[expose] def IsRadical (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) : Prop :=
  _root_.Subgroup.pCore p (ℱ.Out Q) = ⊥

/-- Definitional unfolding of `ℱ.IsRadical p Q`. -/
theorem isRadical_def (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsRadical p Q ↔ _root_.Subgroup.pCore p (ℱ.Out Q) = ⊥ := Iff.rfl

/-- Characterization of `ℱ.IsRadical p Q`. -/
@[grind =]
theorem isRadical_iff (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsRadical p Q ↔ _root_.Subgroup.pCore p (ℱ.Out Q) = ⊥ := Iff.rfl

private def outMulEquivOfIso (ℱ : SubgroupFusion P) {Q R : _root_.Subgroup P} (e : Q ≃* R)
    (he : e ∈ ℱ.Iso Q R) : ℱ.Out Q ≃* ℱ.Out R := by
  have he_aut : ∀ α : MulAut Q, α ∈ ℱ.Aut Q ↔ MulAut.congr e α ∈ ℱ.Aut R := fun α ↦ by
    simp only [mem_aut_iff]
    refine ⟨fun hα ↦ ?_, fun hβ ↦ ?_⟩
    · have h1 : (MulAut.congr e α).toMonoidHom =
          (e.toMonoidHom.comp α.toMonoidHom).comp e.symm.toMonoidHom := by ext r; rfl
      rw [h1]; exact ℱ.comp_mem (ℱ.iso_symm he) (ℱ.comp_mem hα he)
    · have h1 : α.toMonoidHom =
          (e.symm.toMonoidHom.comp (MulAut.congr e α).toMonoidHom).comp e.toMonoidHom := by
        ext q; simp
      rw [h1]; exact ℱ.comp_mem he (ℱ.comp_mem hβ (ℱ.iso_symm he))
  have hcongr_inv : ∀ β : MulAut R, MulAut.congr e (MulAut.congr e.symm β) = β := fun β ↦ by
    ext r; simp
  let autEq : ℱ.Aut Q ≃* ℱ.Aut R :=
    { toFun := fun α ↦ ⟨MulAut.congr e α.1, (he_aut α.1).mp α.2⟩
      invFun := fun β ↦ ⟨MulAut.congr e.symm β.1,
        (he_aut _).mpr (by rw [hcongr_inv]; exact β.2)⟩
      left_inv := fun α ↦ Subtype.ext (by ext q; simp)
      right_inv := fun β ↦ Subtype.ext (by ext r; simp)
      map_mul' := fun α₁ α₂ ↦ Subtype.ext (map_mul (MulAut.congr e) α₁.1 α₂.1) }
  have hinn : ((innSubgroup Q).subgroupOf (ℱ.Aut Q)).map autEq.toMonoidHom =
      (innSubgroup R).subgroupOf (ℱ.Aut R) := by
    ext β
    simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf, mem_innSubgroup_iff,
      MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨α, ⟨q, hq⟩, rfl⟩
      refine ⟨e q, ?_⟩
      ext r
      have hαq : (autEq α).1 r = e (α.1 (e.symm r)) := rfl
      rw [hαq, hq]; simp [MulAut.conj_apply]
    · rintro ⟨r, hr⟩
      refine ⟨autEq.symm β, ⟨e.symm r, ?_⟩, autEq.apply_symm_apply β⟩
      ext q
      have hβq : (autEq.symm β).1 q = e.symm (β.1 (e q)) := rfl
      rw [hβq, hr]; simp [MulAut.conj_apply]
  exact QuotientGroup.congr ((innSubgroup Q).subgroupOf (ℱ.Aut Q))
    ((innSubgroup R).subgroupOf (ℱ.Aut R)) autEq hinn

/-- `IsRadical` is invariant under `ℱ`-conjugacy. -/
theorem IsRadical.of_isConjugate {ℱ : SubgroupFusion P} {p : ℕ} {Q R : _root_.Subgroup P}
    (hQ : ℱ.IsRadical p Q) (hQR : ℱ.IsConjugate Q R) : ℱ.IsRadical p R := by
  obtain ⟨e, he⟩ := (ℱ.isConjugate_iff Q R).mp hQR
  rw [isRadical_iff] at hQ ⊢
  rw [← MulEquiv.map_pCore p (outMulEquivOfIso ℱ e he), hQ, _root_.Subgroup.map_bot]

/-- `IsRadical` is preserved under fusion-system equivalence. -/
theorem IsRadical.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsRadical p Q ↔ ℰ.IsRadical p (Q.map e.toMulEquiv.toMonoidHom) := by
  simp only [isRadical_iff]
  constructor
  · intro h; rw [← MulEquiv.map_pCore p (e.outMulEquiv Q), h, _root_.Subgroup.map_bot]
  · intro h
    have h' := MulEquiv.map_pCore p (e.outMulEquiv Q).symm
    rw [h, _root_.Subgroup.map_bot] at h'; exact h'.symm

/-- In a `p`-saturated fusion system, the ambient group `⊤` is `ℱ`-radical. -/
theorem IsSaturated.isRadical_top {ℱ : SubgroupFusion P} {p : ℕ} [Fact p.Prime]
    (hSat : ℱ.IsSaturated p) : ℱ.IsRadical p ⊤ := by
  have : Finite P := hSat.finite
  have hfn : ℱ.IsFullyNormalized (⊤ : _root_.Subgroup P) := fun R _ ↦ by
    rw [_root_.Subgroup.normalizer_eq_top (H := (⊤ : _root_.Subgroup P))]
    exact (ENat.card_le_card_of_injective Subtype.val_injective).trans_eq
      (ENat.card_congr (_root_.Subgroup.topEquiv (G := P)).toEquiv).symm
  have hfa : ℱ.IsFullyAutomized p ⊤ := ((hSat.2.2 ⊤).1 hfn).2
  have hautP_eq : ℱ.autP ⊤ = innSubgroup (⊤ : _root_.Subgroup P) := by
    apply le_antisymm _ (ℱ.innSubgroup_le_autP ⊤)
    intro α hα
    obtain ⟨n, _, hn⟩ := (ℱ.mem_autP_iff).mp hα
    exact (mem_innSubgroup_iff).mpr ⟨⟨n, trivial⟩, MulEquiv.ext fun x ↦ Subtype.ext (hn x)⟩
  have hndvd : ¬ p ∣ Nat.card (ℱ.Out ⊤) := by
    rw [(_root_.Subgroup.index_eq_card _).symm, ← hautP_eq]; exact hfa.2
  rw [isRadical_iff]
  by_contra hne
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp (_root_.Subgroup.isPGroup_pCore p (ℱ.Out ⊤))
  cases k with
  | zero => rw [pow_zero] at hk; exact hne (_root_.Subgroup.card_eq_one.mp hk)
  | succ m =>
    exact hndvd (dvd_trans (hk ▸ dvd_pow_self p (Nat.succ_ne_zero m))
      (_root_.Subgroup.card_subgroup_dvd_card _))

/-- Every `ℱ`-essential subgroup is `ℱ`-centric. -/
theorem IsEssential.isCentric {ℱ : SubgroupFusion P} {p : ℕ} {Q : _root_.Subgroup P}
    (h : ℱ.IsEssential p Q) : ℱ.IsCentric Q := h.2.1

/-- Every `ℱ`-essential subgroup is fully `ℱ`-normalized. -/
theorem IsEssential.isFullyNormalized {ℱ : SubgroupFusion P} {p : ℕ} {Q : _root_.Subgroup P}
    (h : ℱ.IsEssential p Q) : ℱ.IsFullyNormalized Q := h.2.2.1

/-- Every `ℱ`-essential subgroup of a finite group `P` is `ℱ`-radical. -/
theorem IsEssential.isRadical [Finite P] {ℱ : SubgroupFusion P} {p : ℕ} [Fact p.Prime]
    {Q : _root_.Subgroup P} (h : ℱ.IsEssential p Q) : ℱ.IsRadical p Q := by
  rw [isRadical_iff]; exact h.2.2.2.pCore_eq_bot

end Radical

/-! ### Morphism Generation Closure -/

section Generation

variable {P : Type u} [Group P]

/-- `ℱ.IsGeneratedBy 𝒞 φ` holds if `φ : Q →* R` lies in the composition closure of restrictions
of `ℱ`-automorphisms of subgroups `E` satisfying `𝒞 E`. -/
inductive IsGeneratedBy (ℱ : SubgroupFusion P) (𝒞 : _root_.Subgroup P → Prop) :
    ∀ {Q R : _root_.Subgroup P}, (Q →* R) → Prop
  | of_aut {E Q R : _root_.Subgroup P} (hE : 𝒞 E) (α : MulAut E) (hα : α ∈ ℱ.Aut E)
      (hQE : Q ≤ E) (hRE : R ≤ E) (φ : Q →* R)
      (hφ : ∀ x : Q, (φ x : P) = (α ⟨x.1, hQE x.2⟩ : P)) :
      IsGeneratedBy ℱ 𝒞 φ
  | comp {Q R T : _root_.Subgroup P} {φ : Q →* R} {ψ : R →* T}
      (hφ : IsGeneratedBy ℱ 𝒞 φ) (hψ : IsGeneratedBy ℱ 𝒞 ψ) :
      IsGeneratedBy ℱ 𝒞 (ψ.comp φ)

/-- Every morphism in `ℱ.IsGeneratedBy 𝒞` is an `ℱ`-morphism. -/
theorem IsGeneratedBy.hom {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    {Q R : _root_.Subgroup P} {φ : Q →* R} (h : ℱ.IsGeneratedBy 𝒞 φ) : ℱ.Hom Q R φ := by
  induction h with
  | of_aut _ α hα hQE _ φ hφ =>
    exact ℱ.hom_of_coe_eq (ℱ.restrict_mem hQE ((ℱ.mem_aut_iff).mp hα)) hφ
  | comp _ _ ihφ ihψ => exact ℱ.comp_mem ihφ ihψ

/-- Monotonicity of `IsGeneratedBy` in the generating class `𝒞`. -/
theorem IsGeneratedBy.mono {ℱ : SubgroupFusion P} {𝒞₁ 𝒞₂ : _root_.Subgroup P → Prop}
    (h𝒞 : ∀ E, 𝒞₁ E → 𝒞₂ E) {Q R : _root_.Subgroup P} {φ : Q →* R}
    (h : ℱ.IsGeneratedBy 𝒞₁ φ) : ℱ.IsGeneratedBy 𝒞₂ φ := by
  induction h with
  | of_aut hE α hα hQE hRE φ hφ => exact .of_aut (h𝒞 _ hE) α hα hQE hRE φ hφ
  | comp _ _ ihφ ihψ => exact .comp ihφ ihψ

/-- `IsGeneratedBy` is closed under restricting the domain and shrinking the codomain along equal
ambient maps. -/
theorem IsGeneratedBy.of_le_of_coe_eq {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    {Q R : _root_.Subgroup P} {φ : Q →* R} (h : ℱ.IsGeneratedBy 𝒞 φ)
    {Q' R' : _root_.Subgroup P} (hQ : Q' ≤ Q) (hR : R' ≤ R) {φ' : Q' →* R'}
    (hcoe : ∀ x : Q', (φ' x : P) = (φ ⟨x.1, hQ x.2⟩ : P)) :
    ℱ.IsGeneratedBy 𝒞 φ' := by
  induction h generalizing Q' R' with
  | of_aut hE α hα hQE hRE φ hφ =>
    exact .of_aut hE α hα (le_trans hQ hQE) (le_trans hR hRE) φ' fun x ↦
      (hcoe x).trans (hφ ⟨x.1, hQ x.2⟩)
  | @comp Q S R f g hf hg ihf ihg =>
    let f₀ : Q' →* S := f.comp (_root_.Subgroup.inclusion hQ)
    let S' : _root_.Subgroup P := (S.subtype.comp f₀).range
    have hS' : S' ≤ S := by rintro _ ⟨x, rfl⟩; exact (f₀ x).2
    let f' : Q' →* S' := Subgroup.rangeHom f₀
    have hf' : ℱ.IsGeneratedBy 𝒞 f' := ihf hQ hS' (fun _ ↦ rfl)
    have hg_mem : ∀ y : S', (g ⟨y.1, hS' y.2⟩ : P) ∈ R' := fun y ↦ by
      obtain ⟨x, hx⟩ := y.2
      have hy : (⟨y.1, hS' y.2⟩ : S) = f ⟨x.1, hQ x.2⟩ := Subtype.ext hx.symm
      rw [hy]
      change ((g.comp f) ⟨x.1, hQ x.2⟩ : P) ∈ R'
      rw [← hcoe x]; exact (φ' x).2
    let g' : S' →* R' :=
      MonoidHom.codRestrict (R.subtype.comp (g.comp (_root_.Subgroup.inclusion hS'))) R' hg_mem
    have hg' : ℱ.IsGeneratedBy 𝒞 g' := ihg hS' hR (fun _ ↦ rfl)
    have hcomp : g'.comp f' = φ' := by
      ext x
      have hx : (⟨(f' x : P), hS' (f' x).2⟩ : S) = f ⟨x.1, hQ x.2⟩ := Subtype.ext rfl
      change (g ⟨(f' x : P), hS' (f' x).2⟩ : P) = (φ' x : P)
      rw [hx]; exact (hcoe x).symm
    rw [← hcomp]; exact .comp hf' hg'

/-- Restriction of a generated morphism to a smaller domain subgroup. -/
theorem IsGeneratedBy.restrict {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    {Q' Q R : _root_.Subgroup P} (hQ : Q' ≤ Q) {φ : Q →* R} (h : ℱ.IsGeneratedBy 𝒞 φ) :
    ℱ.IsGeneratedBy 𝒞 (φ.comp (_root_.Subgroup.inclusion hQ)) :=
  h.of_le_of_coe_eq hQ le_rfl (fun _ ↦ rfl)

/-- Every subgroup inclusion is generated whenever `𝒞 ⊤` holds. -/
theorem IsGeneratedBy.inclusion {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    (htop : 𝒞 ⊤) {Q R : _root_.Subgroup P} (hQR : Q ≤ R) :
    ℱ.IsGeneratedBy 𝒞 (_root_.Subgroup.inclusion hQR) :=
  .of_aut htop 1 (one_mem _) le_top le_top _ (fun _ ↦ rfl)

/-- Every identity morphism is generated whenever `𝒞 ⊤` holds. -/
theorem IsGeneratedBy.id {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    (htop : 𝒞 ⊤) (Q : _root_.Subgroup P) : ℱ.IsGeneratedBy 𝒞 (MonoidHom.id Q) :=
  .of_aut htop 1 (one_mem _) le_top le_top _ (fun _ ↦ rfl)

/-- Enlarging the codomain of a generated morphism preserves generation when `𝒞 ⊤` holds. -/
theorem IsGeneratedBy.codRestrict {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    (htop : 𝒞 ⊤) {Q R R' : _root_.Subgroup P} (hR : R ≤ R') {φ : Q →* R}
    (h : ℱ.IsGeneratedBy 𝒞 φ) : ℱ.IsGeneratedBy 𝒞 ((_root_.Subgroup.inclusion hR).comp φ) :=
  .comp h (.inclusion htop hR)

/-- Restricting a generated morphism to its range preserves generation. -/
theorem IsGeneratedBy.range {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    {Q R : _root_.Subgroup P} {φ : Q →* R} (h : ℱ.IsGeneratedBy 𝒞 φ) :
    ℱ.IsGeneratedBy 𝒞 (Subgroup.rangeHom φ) :=
  h.of_le_of_coe_eq le_rfl (by rintro _ ⟨x, rfl⟩; exact (φ x).2) (fun _ ↦ rfl)

private lemma isGeneratedBy_iso_symm_aux {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    {Q R : _root_.Subgroup P} {φ : Q →* R} (h : ℱ.IsGeneratedBy 𝒞 φ) :
    ∀ {Q' R' : _root_.Subgroup P} (hQ : Q' ≤ Q), R' ≤ R → ∀ (e : Q' ≃* R'),
      (∀ x : Q', (e x : P) = (φ ⟨x.1, hQ x.2⟩ : P)) →
      ℱ.IsGeneratedBy 𝒞 e.symm.toMonoidHom := by
  induction h with
  | of_aut hE α hα hQE hRE φ hφ =>
    intro Q' R' hQ hR e he
    refine .of_aut hE α⁻¹ (inv_mem hα) (le_trans hR hRE) (le_trans hQ hQE) e.symm.toMonoidHom
      fun y ↦ ?_
    have h1 : (α ⟨(e.symm y : P), hQE (hQ (e.symm y).2)⟩ : P) = (y : P) := by
      rw [← hφ ⟨(e.symm y : P), hQ (e.symm y).2⟩, ← he (e.symm y)]; simp
    have h2 : α ⟨(e.symm y : P), hQE (hQ (e.symm y).2)⟩ = ⟨y.1, hRE (hR y.2)⟩ := Subtype.ext h1
    have h3 : (⟨(e.symm y : P), hQE (hQ (e.symm y).2)⟩ : _) = α⁻¹ ⟨y.1, hRE (hR y.2)⟩ := by
      have := congrArg α.symm h2
      simpa using this
    exact congrArg Subtype.val h3
  | @comp Q S R f g hf hg ihf ihg =>
    intro Q' R' hQ hR e he
    let f₀ : Q' →* S := f.comp (_root_.Subgroup.inclusion hQ)
    let S' : _root_.Subgroup P := (S.subtype.comp f₀).range
    have hS' : S' ≤ S := by rintro _ ⟨x, rfl⟩; exact (f₀ x).2
    have hf₀_inj : Function.Injective f₀ :=
      (ℱ.injective hf.hom).comp (_root_.Subgroup.inclusion_injective hQ)
    let e₁ : Q' ≃* S' := MulEquiv.ofBijective (Subgroup.rangeHom f₀)
      ⟨fun a b hab ↦ hf₀_inj (Subtype.ext (congrArg (fun z : S' ↦ z.1) hab)),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    have hg_mem : ∀ y : S', (g ⟨y.1, hS' y.2⟩ : P) ∈ R' := fun y ↦ by
      obtain ⟨x, hx⟩ := y.2
      have hy : (⟨y.1, hS' y.2⟩ : S) = f ⟨x.1, hQ x.2⟩ := Subtype.ext hx.symm
      rw [hy]
      change ((g.comp f) ⟨x.1, hQ x.2⟩ : P) ∈ R'
      rw [← he x]; exact (e x).2
    let g' : S' →* R' :=
      MonoidHom.codRestrict (R.subtype.comp (g.comp (_root_.Subgroup.inclusion hS'))) R' hg_mem
    have hg'_bij : Function.Bijective g' := by
      refine ⟨fun a b hab ↦ ?_, fun r ↦ ?_⟩
      · have h1 : (g ⟨a.1, hS' a.2⟩ : P) = (g ⟨b.1, hS' b.2⟩ : P) :=
          congrArg (fun z : R' ↦ z.1) hab
        have h2 : (⟨a.1, hS' a.2⟩ : S) = ⟨b.1, hS' b.2⟩ := ℱ.injective hg.hom (Subtype.ext h1)
        exact Subtype.ext (congrArg (fun z : S ↦ z.1) h2)
      · refine ⟨e₁ (e.symm r), Subtype.ext ?_⟩
        change (g ⟨(f ⟨(e.symm r : P), hQ (e.symm r).2⟩ : P), _⟩ : P) = (r : P)
        have h2 := he (e.symm r); simpa using h2.symm
    let e₂ : S' ≃* R' := MulEquiv.ofBijective g' hg'_bij
    have he₁ : ℱ.IsGeneratedBy 𝒞 e₁.symm.toMonoidHom := ihf hQ hS' e₁ (fun _ ↦ rfl)
    have he₂ : ℱ.IsGeneratedBy 𝒞 e₂.symm.toMonoidHom := ihg hS' hR e₂ (fun _ ↦ rfl)
    have hsymm : e.symm.toMonoidHom = e₁.symm.toMonoidHom.comp e₂.symm.toMonoidHom := by
      ext r
      have hcomp : e₂ (e₁ (e.symm r)) = r := by
        apply Subtype.ext
        change (g ⟨(f ⟨(e.symm r : P), hQ (e.symm r).2⟩ : P), _⟩ : P) = (r : P)
        have h2 := he (e.symm r); simpa using h2.symm
      have hinv : e.symm r = e₁.symm (e₂.symm r) := by
        have := congrArg (fun z ↦ e₁.symm (e₂.symm z)) hcomp
        simpa using this
      exact congrArg Subtype.val hinv
    rw [hsymm]; exact .comp he₂ he₁

/-- The inverse of a generated isomorphism is generated. -/
theorem IsGeneratedBy.iso_symm {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    {Q R : _root_.Subgroup P} {e : Q ≃* R} (h : ℱ.IsGeneratedBy 𝒞 e.toMonoidHom) :
    ℱ.IsGeneratedBy 𝒞 e.symm.toMonoidHom :=
  isGeneratedBy_iso_symm_aux h le_rfl le_rfl e (fun _ ↦ rfl)

/-- The range inverse of any generated morphism is generated. -/
theorem IsGeneratedBy.rangeInv {ℱ : SubgroupFusion P} {𝒞 : _root_.Subgroup P → Prop}
    {Q R : _root_.Subgroup P} {φ : Q →* R} (h : ℱ.IsGeneratedBy 𝒞 φ) :
    ℱ.IsGeneratedBy 𝒞 (Subgroup.rangeInvHom φ (ℱ.injective h.hom)) := by
  have hbij : Function.Bijective (Subgroup.rangeHom φ) :=
    ⟨fun a b hab ↦ ℱ.injective h.hom
      (Subtype.ext (congrArg (fun z : (R.subtype.comp φ).range ↦ z.1) hab)),
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let e : Q ≃* (R.subtype.comp φ).range := MulEquiv.ofBijective (Subgroup.rangeHom φ) hbij
  have hsymm : e.symm.toMonoidHom = Subgroup.rangeInvHom φ (ℱ.injective h.hom) := by
    ext y
    have h2 : e (Subgroup.rangeInvHom φ (ℱ.injective h.hom) y) = y :=
      Subgroup.rangeHom_rangeInvHom φ (ℱ.injective h.hom) y
    exact congrArg (fun z : Q ↦ (z : P)) (e.symm_apply_eq.mpr h2.symm)
  rw [← hsymm]; exact h.range.iso_symm

private lemma isGeneratedBy_map {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) {𝒞 : _root_.Subgroup P → Prop}
    {𝒞' : _root_.Subgroup P' → Prop}
    (h𝒞 : ∀ E, 𝒞 E → 𝒞' (E.map e.toMulEquiv.toMonoidHom)) {Q R : _root_.Subgroup P}
    {φ : Q →* R} (h : ℱ.IsGeneratedBy 𝒞 φ) :
    ℰ.IsGeneratedBy 𝒞' (mapHom e.toMulEquiv φ) := by
  induction h with
  | of_aut hE α hα hQE hRE φ hφ =>
    refine .of_aut (h𝒞 _ hE) (e.autMulEquiv _ ⟨α, hα⟩).1 (e.autMulEquiv _ ⟨α, hα⟩).2
      (_root_.Subgroup.map_mono hQE) (_root_.Subgroup.map_mono hRE)
      (mapHom e.toMulEquiv φ) fun y ↦ ?_
    obtain ⟨x, hx⟩ := (subgroupMapEquiv e.toMulEquiv _).surjective y
    rw [← hx, mapHom_apply]
    have hsub : (⟨(subgroupMapEquiv e.toMulEquiv _ x : P'),
        _root_.Subgroup.map_mono hQE (subgroupMapEquiv e.toMulEquiv _ x).2⟩ :
        ↥(_ : _root_.Subgroup P')) = subgroupMapEquiv e.toMulEquiv _ ⟨x.1, hQE x.2⟩ :=
      Subtype.ext rfl
    rw [hsub, Equiv.autMulEquiv_apply_coe e _ ⟨α, hα⟩ ⟨x.1, hQE x.2⟩, hφ x]
  | comp _ _ ihφ ihψ => rw [mapHom_comp]; exact .comp ihφ ihψ

/-- `IsGeneratedBy` is preserved under fusion-system equivalence. -/
theorem IsGeneratedBy.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) {𝒞 : _root_.Subgroup P → Prop}
    {𝒞' : _root_.Subgroup P' → Prop}
    (h𝒞 : ∀ E, 𝒞 E ↔ 𝒞' (E.map e.toMulEquiv.toMonoidHom)) {Q R : _root_.Subgroup P}
    (φ : Q →* R) :
    ℱ.IsGeneratedBy 𝒞 φ ↔ ℰ.IsGeneratedBy 𝒞' (mapHom e.toMulEquiv φ) := by
  refine ⟨isGeneratedBy_map e (fun E hE ↦ (h𝒞 E).mp hE), fun h' ↦ ?_⟩
  have h𝒞' : ∀ E', 𝒞' E' → 𝒞 (E'.map e.symm.toMulEquiv.toMonoidHom) := fun E' hE' ↦ by
    rw [h𝒞, Equiv.symm_toMulEquiv, e.map_map_symm E']; exact hE'
  have hback := isGeneratedBy_map e.symm h𝒞' h'
  have hQ : (Q.map e.toMulEquiv.toMonoidHom).map e.symm.toMulEquiv.toMonoidHom = Q := by
    rw [Equiv.symm_toMulEquiv]; exact e.map_symm_map Q
  have hR : (R.map e.toMulEquiv.toMonoidHom).map e.symm.toMulEquiv.toMonoidHom = R := by
    rw [Equiv.symm_toMulEquiv]; exact e.map_symm_map R
  exact hback.of_le_of_coe_eq (le_of_eq hQ.symm) (le_of_eq hR.symm) fun x ↦ by
    have h1 : (⟨x.1, (le_of_eq hQ.symm) x.2⟩ :
        ↥((Q.map e.toMulEquiv.toMonoidHom).map e.symm.toMulEquiv.toMonoidHom)) =
        subgroupMapEquiv e.symm.toMulEquiv _ (subgroupMapEquiv e.toMulEquiv Q x) := by
      apply Subtype.ext
      change x.1 = e.symm.toMulEquiv (e.toMulEquiv x.1)
      simp [Equiv.symm_toMulEquiv]
    rw [h1, mapHom_apply, mapHom_apply]
    simp [Equiv.symm_toMulEquiv]

/-- A morphism is essentially generated (at `p`) if it is generated by `ℱ`-automorphisms of `⊤`
and `ℱ`-essential subgroups. -/
abbrev IsEssentialGenerated (ℱ : SubgroupFusion P) (p : ℕ) {Q R : _root_.Subgroup P}
    (φ : Q →* R) : Prop :=
  ℱ.IsGeneratedBy (fun E ↦ E = ⊤ ∨ ℱ.IsEssential p E) φ

/-- Definitional unfolding of `ℱ.IsEssentialGenerated p φ`. -/
theorem isEssentialGenerated_def (ℱ : SubgroupFusion P) (p : ℕ) {Q R : _root_.Subgroup P}
    (φ : Q →* R) :
    ℱ.IsEssentialGenerated p φ ↔ ℱ.IsGeneratedBy (fun E ↦ E = ⊤ ∨ ℱ.IsEssential p E) φ :=
  Iff.rfl

/-- A morphism is centric--radical generated (at `p`) if it is generated by `ℱ`-automorphisms of
`ℱ`-centric `ℱ`-radical subgroups. -/
abbrev IsCentricRadicalGenerated (ℱ : SubgroupFusion P) (p : ℕ) {Q R : _root_.Subgroup P}
    (φ : Q →* R) : Prop :=
  ℱ.IsGeneratedBy (fun E ↦ ℱ.IsCentric E ∧ ℱ.IsRadical p E) φ

/-- Definitional unfolding of `ℱ.IsCentricRadicalGenerated p φ`. -/
theorem isCentricRadicalGenerated_def (ℱ : SubgroupFusion P) (p : ℕ) {Q R : _root_.Subgroup P}
    (φ : Q →* R) :
    ℱ.IsCentricRadicalGenerated p φ ↔
      ℱ.IsGeneratedBy (fun E ↦ ℱ.IsCentric E ∧ ℱ.IsRadical p E) φ :=
  Iff.rfl

/-- In a `p`-saturated fusion system, every essentially generated morphism is centric--radical
generated. -/
theorem IsEssentialGenerated.isCentricRadicalGenerated {ℱ : SubgroupFusion P} {p : ℕ}
    [Fact p.Prime] (hSat : ℱ.IsSaturated p) {Q R : _root_.Subgroup P} {φ : Q →* R}
    (h : ℱ.IsEssentialGenerated p φ) : ℱ.IsCentricRadicalGenerated p φ := by
  have : Finite P := hSat.finite
  refine h.mono fun E hE ↦ ?_
  rcases hE with rfl | hEss
  · exact ⟨ℱ.isCentric_top, hSat.isRadical_top⟩
  · exact ⟨hEss.isCentric, hEss.isRadical⟩

/-- `IsEssentialGenerated` is preserved under fusion-system equivalence. -/
theorem IsEssentialGenerated.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) {Q R : _root_.Subgroup P} (φ : Q →* R) :
    ℱ.IsEssentialGenerated p φ ↔ ℰ.IsEssentialGenerated p (mapHom e.toMulEquiv φ) := by
  refine IsGeneratedBy.congr e (fun E ↦ ?_) φ
  have htop : E = ⊤ ↔ E.map e.toMulEquiv.toMonoidHom = ⊤ :=
    ⟨by rintro rfl; exact _root_.Subgroup.map_top_of_surjective _ e.toMulEquiv.surjective,
      fun h ↦ by
        rw [← e.map_symm_map E, h]
        exact _root_.Subgroup.map_top_of_surjective _ e.toMulEquiv.symm.surjective⟩
  rw [htop, IsEssential.congr e p E]

/-- `IsCentricRadicalGenerated` is preserved under fusion-system equivalence. -/
theorem IsCentricRadicalGenerated.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) {Q R : _root_.Subgroup P} (φ : Q →* R) :
    ℱ.IsCentricRadicalGenerated p φ ↔ ℰ.IsCentricRadicalGenerated p (mapHom e.toMulEquiv φ) :=
  IsGeneratedBy.congr e (fun E ↦ by rw [IsCentric.congr e E, IsRadical.congr e p E]) φ

end Generation

/-! ### Alperin's Fusion Theorem -/

section Alperin

variable {P : Type u} [Group P]

private lemma conj_mem_pointwise_smul {G : Type*} [Group G] (g : G) {S : _root_.Subgroup G}
    {x : G} (hx : x ∈ S) : g * x * g⁻¹ ∈ MulAut.conj g • S :=
  _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
    change g⁻¹ * (g * x * g⁻¹) * g ∈ S
    simpa [mul_assoc] using hx)

private lemma isPGroup_subgroupOf_of_isPGroup {p : ℕ} {G : Type*} [Group G]
    {A B : _root_.Subgroup G} (hA : IsPGroup p A) : IsPGroup p (A.subgroupOf B) :=
  hA.of_injective ((B.subtype.comp (A.subgroupOf B).subtype).codRestrict A fun x ↦ x.2)
    fun _ _ hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : A ↦ z.1) hab))

private lemma exists_fullyNormalized_conjugate [Finite P] (ℱ : SubgroupFusion P)
    (Q : _root_.Subgroup P) :
    ∃ Q' : _root_.Subgroup P, ℱ.IsConjugate Q Q' ∧ ℱ.IsFullyNormalized Q' := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let S : Finset (_root_.Subgroup P) := Finset.univ.filter (fun R ↦ ℱ.IsConjugate Q R)
  have hne : S.Nonempty := ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, ℱ.isConjugate_refl Q⟩⟩
  obtain ⟨Q', hQ'S, hmax⟩ := S.exists_max_image
    (fun R : _root_.Subgroup P ↦ Nat.card (_root_.Subgroup.normalizer (R : Set P))) hne
  have hQQ' : ℱ.IsConjugate Q Q' := (Finset.mem_filter.mp hQ'S).2
  refine ⟨Q', hQQ', fun R hQ'R ↦ ?_⟩
  have hle := hmax R (Finset.mem_filter.mpr ⟨Finset.mem_univ R, ℱ.isConjugate_trans hQQ' hQ'R⟩)
  simpa only [ENat.card_eq_coe_natCard, Nat.cast_le] using hle

private lemma isPGroup_autP {p : ℕ} (hP : IsPGroup p P)
    (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : IsPGroup p (ℱ.autP Q) := by
  rw [autP_def]
  exact (hP.to_subgroup (_root_.Subgroup.normalizer (Q : Set P))).of_surjective
    (Subgroup.normalizerConjHom Q).rangeRestrict (MonoidHom.rangeRestrict_surjective _)

private lemma exists_conj_le_of_isSylow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {A B : _root_.Subgroup G} (hA : IsPGroup p A) (hBp : IsPGroup p B) (hBi : ¬ p ∣ B.index) :
    ∃ g : G, MulAut.conj g • A ≤ B := by
  have : Fintype G := Fintype.ofFinite G
  let S_B : Sylow p G := hBp.toSylow hBi
  obtain ⟨S_A, hAS⟩ := hA.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S_A S_B
  refine ⟨g, ?_⟩
  have h1 : MulAut.conj g • A ≤ MulAut.conj g • (S_A : _root_.Subgroup G) :=
    _root_.Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hAS
  have h2 : MulAut.conj g • (S_A : _root_.Subgroup G) = B := by
    apply SetLike.ext'
    change ((MulAut.conj g • (S_A : _root_.Subgroup G) : _root_.Subgroup G) : Set G) = (S_B : Set G)
    rw [← hg, Sylow.coe_smul, _root_.Subgroup.coe_pointwise_smul]
    rfl
  exact h2 ▸ h1

private lemma not_centralizer_le_of_not_isCentric [Finite P] {ℱ : SubgroupFusion P}
    {Q : _root_.Subgroup P} (hfc : ℱ.IsFullyCentralized Q) (hnc : ¬ ℱ.IsCentric Q) :
    ¬ _root_.Subgroup.centralizer (Q : Set P) ≤ Q := by
  intro hle
  apply hnc
  intro R hQR
  obtain ⟨e, _⟩ := (ℱ.isConjugate_iff Q R).mp hQR
  have hZ : Nat.card (_root_.Subgroup.center Q) = Nat.card (_root_.Subgroup.center R) :=
    Nat.card_congr (Equiv.ofBijective (fun z : _root_.Subgroup.center Q ↦
        ⟨e z.1, _root_.Subgroup.mem_center_iff.mpr fun r ↦ by
          have := _root_.Subgroup.mem_center_iff.mp z.2 (e.symm r)
          simpa [map_mul] using congrArg e this⟩)
      ⟨fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab)),
        fun z ↦ ⟨⟨e.symm z.1, _root_.Subgroup.mem_center_iff.mpr fun q ↦ by
          have := _root_.Subgroup.mem_center_iff.mp z.2 (e q)
          simpa [map_mul] using congrArg e.symm this⟩, Subtype.ext (by simp)⟩⟩)
  have hQ_eq : Nat.card (_root_.Subgroup.centralizer (Q : Set P)) =
      Nat.card (_root_.Subgroup.center Q) :=
    Nat.card_congr (Equiv.ofBijective (fun x : _root_.Subgroup.centralizer (Q : Set P) ↦
        ⟨⟨x.1, hle x.2⟩, _root_.Subgroup.mem_center_iff.mpr fun q ↦
          Subtype.ext (_root_.Subgroup.mem_centralizer_iff.mp x.2 q.1 q.2)⟩)
      ⟨fun a b hab ↦ Subtype.ext (congrArg (fun z : _root_.Subgroup.center Q ↦ (z.1 : P)) hab),
        fun ⟨q, hq⟩ ↦ ⟨⟨q.1, _root_.Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          congrArg Subtype.val (_root_.Subgroup.mem_center_iff.mp hq ⟨y, hy⟩)⟩, rfl⟩⟩)
  have hR_le : Nat.card (_root_.Subgroup.center R) ≤
      Nat.card ↥(R ⊓ _root_.Subgroup.centralizer (R : Set P)) :=
    Nat.card_le_card_of_injective (fun z : _root_.Subgroup.center R ↦
      (⟨z.1.1, z.1.2, _root_.Subgroup.mem_centralizer_iff.mpr fun y hy ↦
        congrArg Subtype.val (_root_.Subgroup.mem_center_iff.mp z.2 ⟨y, hy⟩)⟩ :
        ↥(R ⊓ _root_.Subgroup.centralizer (R : Set P)))) fun _ _ hab ↦
      Subtype.ext (Subtype.ext
        (congrArg (fun z : ↥(R ⊓ _root_.Subgroup.centralizer (R : Set P)) ↦ z.1) hab))
  have hfc_nat : Nat.card (_root_.Subgroup.centralizer (R : Set P)) ≤
      Nat.card (_root_.Subgroup.centralizer (Q : Set P)) := by
    have hle_e := hfc R hQR
    simpa only [ENat.card_eq_coe_natCard, Nat.cast_le] using hle_e
  have hcard_eq : Nat.card ↥(R ⊓ _root_.Subgroup.centralizer (R : Set P)) =
      Nat.card (_root_.Subgroup.centralizer (R : Set P)) :=
    le_antisymm (_root_.Subgroup.card_le_of_le inf_le_right)
      (le_trans hfc_nat (by rw [hQ_eq, hZ]; exact hR_le))
  exact (_root_.Subgroup.eq_of_le_of_card_ge inf_le_right (le_of_eq hcard_eq.symm)) ▸ inf_le_left

private def essentialGenAut (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) :
    _root_.Subgroup (ℱ.Aut Q) where
  carrier := {β : ℱ.Aut Q | ℱ.IsEssentialGenerated p β.1.toMonoidHom}
  one_mem' := .id (Or.inl rfl) Q
  mul_mem' hβ hγ := .comp hγ hβ
  inv_mem' hβ := hβ.iso_symm

private lemma isCentric_of_essentialGenAut_ne_top [Finite P] {ℱ : SubgroupFusion P} {p : ℕ}
    {Q : _root_.Subgroup P} (hfc : ℱ.IsFullyCentralized Q) (hrec : ℱ.IsReceptive Q)
    (ih : ∀ ⦃Q' R' : _root_.Subgroup P⦄ ⦃ψ : Q' →* R'⦄,
      Nat.card Q < Nat.card Q' → ℱ.Hom Q' R' ψ → ℱ.IsEssentialGenerated p ψ)
    (hHne : essentialGenAut ℱ p Q ≠ ⊤) : ℱ.IsCentric Q := by
  by_contra hnc
  obtain ⟨x, hxC, hxQ⟩ := IsConcreteLE.not_le_iff_exists.mp
    (not_centralizer_le_of_not_isCentric hfc hnc)
  apply hHne
  rw [eq_top_iff]
  intro β _
  have hxN : x ∈ _root_.Subgroup.normalizer (Q : Set P) :=
    _root_.Subgroup.centralizer_le_normalizer (Q : Set P) hxC
  have hxRec : x ∈ ℱ.receptiveNormalizer β.1 := by
    rw [mem_receptiveNormalizer_iff]
    refine ⟨hxN, ?_⟩
    have h1 : Subgroup.normalizerConjHom Q ⟨x, hxN⟩ = 1 := by
      ext q
      change x * (q : P) * x⁻¹ = (q : P)
      rw [← _root_.Subgroup.mem_centralizer_iff.mp hxC q.1 q.2, mul_inv_cancel_right]
    rw [h1, map_one]; exact one_mem _
  have hltQ : Q < ℱ.receptiveNormalizer β.1 :=
    lt_of_le_of_ne (ℱ.le_receptiveNormalizer β.1) fun heq ↦ hxQ (heq.symm ▸ hxRec)
  obtain ⟨ψ, hψ, hext⟩ := hrec Q β.1 ((ℱ.mem_aut_iff).mp β.2)
  exact (ih (_root_.Subgroup.card_lt_of_lt hltQ) hψ).of_le_of_coe_eq
    (ℱ.le_receptiveNormalizer β.1) _root_.Subgroup.le_normalizer (fun q ↦ (hext q).symm)

private lemma autP_le_essentialGenAut [Finite P] {ℱ : SubgroupFusion P} {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P) {Q : _root_.Subgroup P} (hQlt : Q < ⊤)
    (ih : ∀ ⦃Q' R' : _root_.Subgroup P⦄ ⦃ψ : Q' →* R'⦄,
      Nat.card Q < Nat.card Q' → ℱ.Hom Q' R' ψ → ℱ.IsEssentialGenerated p ψ) :
    (ℱ.autP Q).subgroupOf (ℱ.Aut Q) ≤ essentialGenAut ℱ p Q := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hQ_lt_N : Q < _root_.Subgroup.normalizer (Q : Set P) :=
    Group.normalizerCondition_of_isNilpotent Q hQlt
  intro β hβ
  obtain ⟨n, hn, hconj⟩ := (ℱ.mem_autP_iff).mp hβ
  have hnn : ∀ y ∈ _root_.Subgroup.normalizer (Q : Set P),
      n * y * n⁻¹ ∈ _root_.Subgroup.normalizer (Q : Set P) := fun y hy ↦
    mul_mem (mul_mem hn hy) (inv_mem hn)
  let ψ := Subgroup.conjHom (_root_.Subgroup.normalizer (Q : Set P))
    (_root_.Subgroup.normalizer (Q : Set P)) n hnn
  exact (ih (_root_.Subgroup.card_lt_of_lt hQ_lt_N) (ℱ.conj_mem n hnn)).of_le_of_coe_eq
    _root_.Subgroup.le_normalizer _root_.Subgroup.le_normalizer hconj

private lemma index_subgroupOf_not_dvd {p : ℕ} {G : Type*} [Group G] [Finite G]
    {A H : _root_.Subgroup G} (hAH : A ≤ H) (hndvd : ¬ p ∣ A.index) :
    ¬ p ∣ (A.subgroupOf H).index := by
  intro hdvd
  apply hndvd
  have hcard_eq : Nat.card (A.subgroupOf H) = Nat.card A :=
    Nat.card_congr (Equiv.ofBijective (fun x : A.subgroupOf H ↦ (⟨x.1.1, x.2⟩ : A))
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : A ↦ z.1) hab)),
      fun y ↦ ⟨⟨⟨y.1, hAH y.2⟩, y.2⟩, rfl⟩⟩)
  have h1 := _root_.Subgroup.card_mul_index A
  have h2 := _root_.Subgroup.card_mul_index H
  have h3 := _root_.Subgroup.card_mul_index (A.subgroupOf H)
  rw [hcard_eq] at h3
  have hmul : (A.subgroupOf H).index * H.index = A.index :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (by rw [← mul_assoc, h3, h2, h1])
  rw [← hmul]
  exact dvd_mul_of_dvd_left hdvd H.index

private lemma stronglyPEmbedded_of_essentialGenAut_ne_top [Finite P] {ℱ : SubgroupFusion P}
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) {Q : _root_.Subgroup P} (hQlt : Q < ⊤)
    (hCent : ℱ.IsCentric Q) (hfa : ℱ.IsFullyAutomized p Q) (hrec : ℱ.IsReceptive Q)
    (ih : ∀ ⦃Q' R' : _root_.Subgroup P⦄ ⦃ψ : Q' →* R'⦄,
      Nat.card Q < Nat.card Q' → ℱ.Hom Q' R' ψ → ℱ.IsEssentialGenerated p ψ)
    (hHne : essentialGenAut ℱ p Q ≠ ⊤) :
    HasStronglyPEmbeddedSubgroup p (ℱ.Out Q) := by
  classical
  have : Group.IsNilpotent P := hP.isNilpotent
  let H : _root_.Subgroup (ℱ.Aut Q) := essentialGenAut ℱ p Q
  let innQ : _root_.Subgroup (ℱ.Aut Q) := (innSubgroup Q).subgroupOf (ℱ.Aut Q)
  let autPQ : _root_.Subgroup (ℱ.Aut Q) := (ℱ.autP Q).subgroupOf (ℱ.Aut Q)
  have hQ_lt_N : Q < _root_.Subgroup.normalizer (Q : Set P) :=
    Group.normalizerCondition_of_isNilpotent Q hQlt
  have hautPQ_le_H : autPQ ≤ H := autP_le_essentialGenAut hP hQlt ih
  have hinnQ_le_autPQ : innQ ≤ autPQ := fun _ hβ ↦ ℱ.innSubgroup_le_autP Q hβ
  have hinnQ_le_H : innQ ≤ H := le_trans hinnQ_le_autPQ hautPQ_le_H
  let π := QuotientGroup.mk' innQ
  let M : _root_.Subgroup (ℱ.Out Q) := H.map π
  have hmemM_iff : ∀ β : ℱ.Aut Q, π β ∈ M ↔ β ∈ H := fun β ↦ by
    refine ⟨fun hβM ↦ ?_, fun hβH ↦ _root_.Subgroup.mem_map_of_mem π hβH⟩
    obtain ⟨h, hhH, hπ⟩ := _root_.Subgroup.mem_map.mp hβM
    have hker : h⁻¹ * β ∈ innQ := (QuotientGroup.eq_one_iff _).mp (by
      change π (h⁻¹ * β) = 1
      rw [map_mul, map_inv, hπ, inv_mul_cancel])
    have : β = h * (h⁻¹ * β) := by group
    rw [this]; exact mul_mem hhH (hinnQ_le_H hker)
  have hMlt : M < ⊤ := lt_top_iff_ne_top.mpr fun hMtop ↦ hHne (eq_top_iff.mpr fun β _ ↦
    (hmemM_iff β).mp (hMtop ▸ _root_.Subgroup.mem_top (π β)))
  have hp_dvd_M : p ∣ Nat.card M := by
    obtain ⟨n, hnN, hnQ⟩ := IsConcreteLE.exists_of_lt hQ_lt_N
    let β₀ : ℱ.Aut Q := ⟨Subgroup.normalizerConjHom Q ⟨n, hnN⟩,
      ℱ.autP_le_aut Q ⟨⟨n, hnN⟩, rfl⟩⟩
    have hβ₀_ninn : β₀ ∉ innQ := by
      intro hmem
      obtain ⟨q, hq⟩ := (mem_innSubgroup_iff).mp hmem
      have hcent : q.1⁻¹ * n ∈ _root_.Subgroup.centralizer (Q : Set P) := by
        rw [_root_.Subgroup.mem_centralizer_iff]
        intro y hy
        have h1 : (β₀.1 ⟨y, hy⟩ : P) = (MulAut.conj q ⟨y, hy⟩ : P) :=
          congrArg (fun f : MulAut Q ↦ (f ⟨y, hy⟩ : P)) hq
        change n * y * n⁻¹ = q.1 * y * q.1⁻¹ at h1
        calc y * (q.1⁻¹ * n) = q.1⁻¹ * (q.1 * y * q.1⁻¹) * n := by group
          _ = q.1⁻¹ * (n * y * n⁻¹) * n := by rw [h1]
          _ = q.1⁻¹ * n * y := by group
      exact hnQ (by simpa [mul_assoc] using mul_mem q.2 (hCent Q (ℱ.isConjugate_refl Q) hcent))
    have hne1 : π β₀ ≠ 1 := fun h1 ↦ hβ₀_ninn ((QuotientGroup.eq_one_iff _).mp h1)
    let K : _root_.Subgroup (ℱ.Out Q) := autPQ.map π
    have hKne : K ≠ ⊥ := fun hbot ↦ hne1 (by
      have : π β₀ ∈ K := _root_.Subgroup.mem_map_of_mem π ⟨⟨n, hnN⟩, rfl⟩
      rwa [hbot, _root_.Subgroup.mem_bot] at this)
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp (hfa.1.map π)
    have hdvdK : p ∣ Nat.card K := by
      cases k with
      | zero => rw [pow_zero] at hk; exact absurd (_root_.Subgroup.card_eq_one.mp hk) hKne
      | succ m => rw [hk]; exact dvd_pow_self p (Nat.succ_ne_zero m)
    exact dvd_trans hdvdK (_root_.Subgroup.card_dvd_of_le (_root_.Subgroup.map_mono hautPQ_le_H))
  refine (hasStronglyPEmbeddedSubgroup_iff_of_finite p (ℱ.Out Q)).mpr
    ⟨M, hMlt, hp_dvd_M, fun g hgM hdvdInf ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective innQ g
  have hγH : γ ∉ H := fun hγ ↦ hgM ((hmemM_iff γ).mpr hγ)
  let I : _root_.Subgroup (ℱ.Out Q) := M ⊓ (MulAut.conj (π γ) • M)
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨u, huord⟩ := exists_prime_orderOf_dvd_card (G := I) p
    (by rwa [← Nat.card_eq_fintype_card])
  let U : _root_.Subgroup (ℱ.Out Q) := _root_.Subgroup.zpowers (u : ℱ.Out Q)
  have hU_le : U ≤ I := _root_.Subgroup.zpowers_le.mpr u.2
  have hUcard : Nat.card U = p := by
    rw [Nat.card_zpowers, _root_.Subgroup.orderOf_coe u, huord]
  let S₀ : _root_.Subgroup (ℱ.Aut Q) := U.comap π
  have hS₀_le_H : S₀ ≤ H := fun x hx ↦ (hmemM_iff x).mp (hU_le hx).1
  have hconjS₀_le_H : MulAut.conj γ⁻¹ • S₀ ≤ H := fun y hy ↦ by
    rw [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have h1 : π (γ * y * γ⁻¹) ∈ MulAut.conj (π γ) • M := (hU_le hy).2
    rw [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
    have h2 : (MulAut.conj (π γ))⁻¹ • π (γ * y * γ⁻¹) = π y := by
      change (π γ)⁻¹ * π (γ * y * γ⁻¹) * π γ = π y
      simp only [map_mul, map_inv]; group
    rw [h2] at h1
    exact (hmemM_iff y).mp h1
  have hS₀_p : IsPGroup p S₀ := by
    let f : S₀ →* U := MonoidHom.codRestrict (π.comp S₀.subtype) U (fun x ↦ x.2)
    have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective innQ y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hcard_eq : Nat.card S₀ = Nat.card f.ker * Nat.card U := by
      have h1 := _root_.Subgroup.card_mul_index f.ker
      have h2 : f.ker.index = Nat.card U := by
        rw [_root_.Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
      rw [← h2, h1]
    have hker_le : ∀ x : f.ker, x.1.1 ∈ autPQ := fun x ↦
      hinnQ_le_autPQ ((QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val x.2))
    have hker_p : IsPGroup p f.ker :=
      hfa.1.of_injective ((S₀.subtype.comp f.ker.subtype).codRestrict autPQ hker_le)
        fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : autPQ ↦ z.1) hab))
    obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := p)).mp hker_p
    rw [IsPGroup.iff_card]
    exact ⟨a + 1, by rw [hcard_eq, ha, hUcard, pow_succ]⟩
  have hautPQ_H_p : IsPGroup p (autPQ.subgroupOf H) := isPGroup_subgroupOf_of_isPGroup hfa.1
  have hautPQ_H_idx : ¬ p ∣ (autPQ.subgroupOf H).index :=
    index_subgroupOf_not_dvd hautPQ_le_H hfa.2
  obtain ⟨α₁, hα₁⟩ := exists_conj_le_of_isSylow
    (isPGroup_subgroupOf_of_isPGroup (B := H) hS₀_p) hautPQ_H_p hautPQ_H_idx
  have hconjS₀_p : IsPGroup p ↥(MulAut.conj γ⁻¹ • S₀) :=
    hS₀_p.of_equiv (MulEquiv.subgroupMap (MulAut.conj γ⁻¹) S₀)
  obtain ⟨α₂, hα₂⟩ := exists_conj_le_of_isSylow
    (isPGroup_subgroupOf_of_isPGroup (B := H) hconjS₀_p) hautPQ_H_p hautPQ_H_idx
  obtain ⟨s₀, hs₀⟩ := QuotientGroup.mk'_surjective innQ (u : ℱ.Out Q)
  have hs₀_mem : s₀ ∈ S₀ := by change π s₀ ∈ U; rw [hs₀]; exact _root_.Subgroup.mem_zpowers _
  have hs₀_ninn : s₀ ∉ innQ := fun hmem ↦ by
    have h1 : u = 1 := Subtype.ext (hs₀.symm.trans ((QuotientGroup.eq_one_iff _).mpr hmem))
    rw [h1, orderOf_one] at huord
    exact (Nat.Prime.ne_one Fact.out) huord.symm
  let γ' : ℱ.Aut Q := α₁.1 * γ * α₂.1⁻¹
  let s₁ : ℱ.Aut Q := α₁.1 * s₀ * α₁.1⁻¹
  have hs₁_autP : s₁ ∈ autPQ :=
    hα₁ (conj_mem_pointwise_smul α₁ (x := ⟨s₀, hS₀_le_H hs₀_mem⟩) hs₀_mem)
  have hs₁_ninn : s₁ ∉ innQ := fun hmem ↦ hs₀_ninn (by
    have hnorm : innQ.Normal := _root_.Subgroup.Normal.subgroupOf (instNormalInnSubgroup Q) _
    simpa [s₁, mul_assoc] using hnorm.conj_mem' s₁ hmem α₁.1)
  have hconj_s₁_autP : γ'⁻¹ * s₁ * γ' ∈ autPQ := by
    have hconj_eq : γ'⁻¹ * s₁ * γ' = α₂.1 * (γ⁻¹ * s₀ * γ) * α₂.1⁻¹ := by
      simp only [γ', s₁]; group
    have hmid : γ⁻¹ * s₀ * γ ∈ MulAut.conj γ⁻¹ • S₀ :=
      conj_mem_pointwise_smul γ⁻¹ hs₀_mem
    rw [hconj_eq]
    exact hα₂ (conj_mem_pointwise_smul α₂ (x := ⟨γ⁻¹ * s₀ * γ, hconjS₀_le_H hmid⟩) hmid)
  obtain ⟨n, hnN, hn_eq⟩ := (ℱ.mem_autP_iff).mp hs₁_autP
  have hn_hom : Subgroup.normalizerConjHom Q ⟨n, hnN⟩ = s₁.1 :=
    MulEquiv.ext fun q ↦ Subtype.ext (hn_eq q).symm
  have hnQ : n ∉ Q := fun hnQ ↦ hs₁_ninn (by
    rw [_root_.Subgroup.mem_subgroupOf, mem_innSubgroup_iff]
    refine ⟨⟨n, hnQ⟩, ?_⟩
    rw [← hn_hom]; ext q; rfl)
  have hn_rec : n ∈ ℱ.receptiveNormalizer (γ'⁻¹).1 := by
    rw [mem_receptiveNormalizer_iff]
    refine ⟨hnN, ?_⟩
    rw [hn_hom]
    have hcongr : MulAut.congr (γ'⁻¹).1 s₁.1 = (γ'⁻¹ * s₁ * γ').1 := by
      ext q; simp only [MulAut.congr_apply, _root_.Subgroup.coe_mul]; rfl
    rw [hcongr]; exact hconj_s₁_autP
  have hQ_lt_rec : Q < ℱ.receptiveNormalizer (γ'⁻¹).1 :=
    lt_of_le_of_ne (ℱ.le_receptiveNormalizer (γ'⁻¹).1) fun heq ↦ hnQ (heq.symm ▸ hn_rec)
  obtain ⟨ψ, hψ, hext⟩ := hrec Q (γ'⁻¹).1 ((ℱ.mem_aut_iff).mp (γ'⁻¹).2)
  have hγ'inv_H : γ'⁻¹ ∈ H :=
    (ih (_root_.Subgroup.card_lt_of_lt hQ_lt_rec) hψ).of_le_of_coe_eq
      (ℱ.le_receptiveNormalizer (γ'⁻¹).1) _root_.Subgroup.le_normalizer (fun q ↦ (hext q).symm)
  have hγ'_H : γ' ∈ H := by simpa using inv_mem hγ'inv_H
  have hγ_H' : γ ∈ H := by
    have : γ = α₁.1⁻¹ * γ' * α₂.1 := by simp only [γ']; group
    rw [this]; exact mul_mem (mul_mem (inv_mem α₁.2) hγ'_H) α₂.2
  exact hγH hγ_H'

private lemma aut_isEssentialGenerated_of_fullyNormalized {ℱ : SubgroupFusion P} {p : ℕ}
    [Fact p.Prime] (hSat : ℱ.IsSaturated p) {Q : _root_.Subgroup P} (hQlt : Q < ⊤)
    (hfn : ℱ.IsFullyNormalized Q)
    (ih : ∀ ⦃Q' R' : _root_.Subgroup P⦄ ⦃ψ : Q' →* R'⦄,
      Nat.card Q < Nat.card Q' → ℱ.Hom Q' R' ψ → ℱ.IsEssentialGenerated p ψ)
    (α : ℱ.Aut Q) : ℱ.IsEssentialGenerated p α.1.toMonoidHom := by
  have : Finite P := hSat.finite
  have hfc : ℱ.IsFullyCentralized Q := ((hSat.2.2 Q).1 hfn).1
  have hfa : ℱ.IsFullyAutomized p Q := ((hSat.2.2 Q).1 hfn).2
  have hrec : ℱ.IsReceptive Q := (hSat.2.2 Q).2 hfc
  suffices hHtop : essentialGenAut ℱ p Q = ⊤ by
    have hmem : α ∈ essentialGenAut ℱ p Q := hHtop ▸ _root_.Subgroup.mem_top α
    exact hmem
  by_contra hHne
  have hCent : ℱ.IsCentric Q := isCentric_of_essentialGenAut_ne_top hfc hrec ih hHne
  have hSE : HasStronglyPEmbeddedSubgroup p (ℱ.Out Q) :=
    stronglyPEmbedded_of_essentialGenAut_ne_top hSat.isPGroup hQlt hCent hfa hrec ih hHne
  have hEss : ℱ.IsEssential p Q := ⟨hQlt, hCent, hfn, hSE⟩
  exact hHne (eq_top_iff.mpr fun β _ ↦ .of_aut (Or.inr hEss) β.1 β.2 le_rfl le_rfl _ (fun _ ↦ rfl))

private lemma iso_isEssentialGenerated_to_fullyNormalized {ℱ : SubgroupFusion P} {p : ℕ}
    [Fact p.Prime] (hSat : ℱ.IsSaturated p) {Q R : _root_.Subgroup P} (hQlt : Q < ⊤)
    (hfn : ℱ.IsFullyNormalized Q) (hcard : Nat.card R = Nat.card Q)
    (ih : ∀ ⦃Q' R' : _root_.Subgroup P⦄ ⦃ψ : Q' →* R'⦄,
      Nat.card Q < Nat.card Q' → ℱ.Hom Q' R' ψ → ℱ.IsEssentialGenerated p ψ)
    (φ : R ≃* Q) (hφ : φ ∈ ℱ.Iso R Q) : ℱ.IsEssentialGenerated p φ.toMonoidHom := by
  have : Finite P := hSat.finite
  have hP : IsPGroup p P := hSat.isPGroup
  have : Group.IsNilpotent P := hP.isNilpotent
  have hfc : ℱ.IsFullyCentralized Q := ((hSat.2.2 Q).1 hfn).1
  have hfa : ℱ.IsFullyAutomized p Q := ((hSat.2.2 Q).1 hfn).2
  have hrec : ℱ.IsReceptive Q := (hSat.2.2 Q).2 hfc
  have hle_aut : (ℱ.autP R).map (MulAut.congr φ).toMonoidHom ≤ ℱ.Aut Q := by
    rintro _ ⟨β, hβ, rfl⟩
    rw [mem_aut_iff]
    have h1 : ((MulAut.congr φ).toMonoidHom β).toMonoidHom =
        (φ.toMonoidHom.comp β.toMonoidHom).comp φ.symm.toMonoidHom := by ext q; rfl
    rw [h1]; exact ℱ.comp_mem (ℱ.iso_symm hφ) (ℱ.comp_mem (ℱ.autP_le_aut R hβ) hφ)
  let A : _root_.Subgroup (ℱ.Aut Q) :=
    ((ℱ.autP R).map (MulAut.congr φ).toMonoidHom).subgroupOf (ℱ.Aut Q)
  have hAp : IsPGroup p A :=
    isPGroup_subgroupOf_of_isPGroup ((isPGroup_autP hP ℱ R).map (MulAut.congr φ).toMonoidHom)
  obtain ⟨χ, hχ⟩ := exists_conj_le_of_isSylow hAp hfa.1 hfa.2
  let ψ : R ≃* Q := φ.trans χ.1
  have hψ_iso : ψ ∈ ℱ.Iso R Q := ℱ.iso_trans hφ ((ℱ.mem_aut_iff).mp χ.2)
  have hN_le_rec : _root_.Subgroup.normalizer (R : Set P) ≤ ℱ.receptiveNormalizer ψ := fun n hn ↦ by
    rw [mem_receptiveNormalizer_iff]
    refine ⟨hn, ?_⟩
    let β := Subgroup.normalizerConjHom R ⟨n, hn⟩
    let a : ℱ.Aut Q := ⟨MulAut.congr φ β, hle_aut ⟨β, ⟨⟨n, hn⟩, rfl⟩, rfl⟩⟩
    have haA : a ∈ A := ⟨β, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
    have hB : (χ * a * χ⁻¹ : ℱ.Aut Q) ∈ (ℱ.autP Q).subgroupOf (ℱ.Aut Q) :=
      hχ (conj_mem_pointwise_smul χ haA)
    have heq : MulAut.congr ψ β = (χ * a * χ⁻¹ : ℱ.Aut Q).1 := by
      ext q; simp only [ψ, a, MulAut.congr_apply, _root_.Subgroup.coe_mul]; rfl
    rw [heq]; exact hB
  have hRlt : R < ⊤ := lt_top_iff_ne_top.mpr fun hRtop ↦ hQlt.ne
    (_root_.Subgroup.eq_top_of_card_eq Q
      (by rw [← hcard, hRtop, Nat.card_congr (_root_.Subgroup.topEquiv (G := P)).toEquiv]))
  have hR_lt_rec : R < ℱ.receptiveNormalizer ψ :=
    lt_of_lt_of_le (Group.normalizerCondition_of_isNilpotent R hRlt) hN_le_rec
  obtain ⟨ψext, hψext, hext⟩ := hrec R ψ hψ_iso
  have hψ_gen : ℱ.IsEssentialGenerated p ψ.toMonoidHom :=
    (ih (hcard ▸ _root_.Subgroup.card_lt_of_lt hR_lt_rec) hψext).of_le_of_coe_eq
      (ℱ.le_receptiveNormalizer ψ) _root_.Subgroup.le_normalizer (fun r ↦ (hext r).symm)
  have hχ_gen : ℱ.IsEssentialGenerated p (χ⁻¹).1.toMonoidHom :=
    aut_isEssentialGenerated_of_fullyNormalized hSat hQlt hfn ih χ⁻¹
  have hfac : φ.toMonoidHom = (χ⁻¹).1.toMonoidHom.comp ψ.toMonoidHom := by
    ext r; change (φ r : P) = (χ.1.symm (χ.1 (φ r)) : P); simp
  rw [hfac]; exact .comp hψ_gen hχ_gen

/-- **Alperin's Fusion Theorem (essential form)**: in a `p`-saturated fusion system `ℱ`, every
`ℱ`-morphism is a composition of restrictions of `ℱ`-automorphisms of `⊤` and `ℱ`-essential
subgroups. -/
theorem IsSaturated.isEssentialGenerated {ℱ : SubgroupFusion P} {p : ℕ} [Fact p.Prime]
    (hSat : ℱ.IsSaturated p) {Q R : _root_.Subgroup P} {φ : Q →* R} (hφ : ℱ.Hom Q R φ) :
    ℱ.IsEssentialGenerated p φ := by
  have : Finite P := hSat.finite
  suffices hmain : ∀ n : ℕ, ∀ (Q R : _root_.Subgroup P) (φ : Q →* R),
      Nat.card P - Nat.card Q = n → ℱ.Hom Q R φ → ℱ.IsEssentialGenerated p φ from
    hmain (Nat.card P - Nat.card Q) Q R φ rfl hφ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro Q R φ hn hφ
    let R₁ : _root_.Subgroup P := (R.subtype.comp φ).range
    have hR₁_le : R₁ ≤ R := by rintro _ ⟨x, rfl⟩; exact (φ x).2
    have hbij : Function.Bijective (Subgroup.rangeHom φ) :=
      ⟨fun a b hab ↦ ℱ.injective hφ (Subtype.ext (congrArg (fun z : R₁ ↦ z.1) hab)),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    let e : Q ≃* R₁ := MulEquiv.ofBijective (Subgroup.rangeHom φ) hbij
    have he_iso : e ∈ ℱ.Iso Q R₁ := ℱ.range_mem hφ
    have hfac : φ = (_root_.Subgroup.inclusion hR₁_le).comp e.toMonoidHom := by ext x; rfl
    rw [hfac]
    refine .codRestrict (Or.inl rfl) hR₁_le ?_
    by_cases hQtop : Q = ⊤
    · subst hQtop
      have hR₁_top : R₁ = ⊤ := _root_.Subgroup.eq_top_of_card_eq R₁
        ((Nat.card_congr e.symm.toEquiv).trans
          (Nat.card_congr (_root_.Subgroup.topEquiv (G := P)).toEquiv))
      let α : MulAut (⊤ : _root_.Subgroup P) := e.trans (MulEquiv.subgroupCongr hR₁_top)
      have hα : α ∈ ℱ.Aut ⊤ := (ℱ.mem_aut_iff).mpr (ℱ.hom_of_coe_eq he_iso fun _ ↦ rfl)
      exact .of_aut (Or.inl rfl) α hα le_top le_top _ (fun _ ↦ rfl)
    obtain ⟨Q', hQQ', hfn⟩ := exists_fullyNormalized_conjugate ℱ Q
    obtain ⟨eQ, heQ⟩ := (ℱ.isConjugate_iff Q Q').mp hQQ'
    have hcard_Q' : Nat.card Q' = Nat.card Q := Nat.card_congr eQ.symm.toEquiv
    have hcard_R₁ : Nat.card R₁ = Nat.card Q' :=
      (Nat.card_congr e.symm.toEquiv).trans hcard_Q'.symm
    have hQ'lt : Q' < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hQtop
      (_root_.Subgroup.eq_top_of_card_eq Q
        (by rw [← hcard_Q', htop, Nat.card_congr (_root_.Subgroup.topEquiv (G := P)).toEquiv]))
    have ihQ' : ∀ ⦃A B : _root_.Subgroup P⦄ ⦃ψ : A →* B⦄,
        Nat.card Q' < Nat.card A → ℱ.Hom A B ψ → ℱ.IsEssentialGenerated p ψ := fun A B ψ hlt hψ ↦ by
      have hAle : Nat.card A ≤ Nat.card P := by
        rw [← Nat.card_congr (_root_.Subgroup.topEquiv (G := P)).toEquiv]
        exact _root_.Subgroup.card_le_of_le le_top
      exact ihn _ (by omega) A B ψ rfl hψ
    let eR : R₁ ≃* Q' := e.symm.trans eQ
    have heR : eR ∈ ℱ.Iso R₁ Q' := ℱ.iso_trans (ℱ.iso_symm he_iso) heQ
    have heQ_gen : ℱ.IsEssentialGenerated p eQ.toMonoidHom :=
      iso_isEssentialGenerated_to_fullyNormalized hSat hQ'lt hfn hcard_Q'.symm ihQ' eQ heQ
    have heR_gen : ℱ.IsEssentialGenerated p eR.toMonoidHom :=
      iso_isEssentialGenerated_to_fullyNormalized hSat hQ'lt hfn hcard_R₁ ihQ' eR heR
    have he_eq : e.toMonoidHom = eR.symm.toMonoidHom.comp eQ.toMonoidHom := by
      ext q; change (e q : P) = (e (eQ.symm (eQ q)) : P); simp
    rw [he_eq]; exact .comp heQ_gen heR_gen.iso_symm

/-- **Alperin--Goldschmidt Fusion Theorem (centric--radical form)**: in a `p`-saturated fusion
system `ℱ`, every `ℱ`-morphism is generated by `ℱ`-automorphisms of `ℱ`-centric `ℱ`-radical
subgroups. -/
theorem IsSaturated.isCentricRadicalGenerated {ℱ : SubgroupFusion P} {p : ℕ} [Fact p.Prime]
    (hSat : ℱ.IsSaturated p) {Q R : _root_.Subgroup P} {φ : Q →* R} (hφ : ℱ.Hom Q R φ) :
    ℱ.IsCentricRadicalGenerated p φ :=
  (hSat.isEssentialGenerated hφ).isCentricRadicalGenerated hSat

end Alperin

/-! ### Burnside's Fusion Theorem -/

section Burnside

variable {P : Type u} [Group P]

/-- A fusion system over an abelian group has no `ℱ`-essential subgroups. -/
theorem not_isEssential_of_isMulCommutative [IsMulCommutative P] (ℱ : SubgroupFusion P)
    (p : ℕ) (Q : _root_.Subgroup P) : ¬ ℱ.IsEssential p Q := by
  intro hEss
  have hle : _root_.Subgroup.centralizer (Q : Set P) ≤ Q := hEss.isCentric Q (ℱ.isConjugate_refl Q)
  have htop : _root_.Subgroup.centralizer (Q : Set P) = ⊤ := eq_top_iff.mpr fun x _ ↦
    _root_.Subgroup.mem_centralizer_iff.mpr fun y _ ↦
      (isMulCommutative_iff.mp ‹IsMulCommutative P›) y x
  rw [htop] at hle
  exact hEss.1.ne (top_le_iff.mp hle)

private lemma exists_hom_top_of_isEssentialGenerated_of_isMulCommutative [IsMulCommutative P]
    {ℱ : SubgroupFusion P} {p : ℕ} {Q R : _root_.Subgroup P} {φ : Q →* R}
    (hgen : ℱ.IsEssentialGenerated p φ) :
    ∃ α ∈ ℱ.Aut ⊤, ∀ x : Q, (φ x : P) = (α ⟨x.1, trivial⟩ : P) := by
  induction hgen with
  | of_aut hE α hα _ _ _ hφ =>
    rcases hE with rfl | hEss
    · exact ⟨α, hα, hφ⟩
    · exact absurd hEss (ℱ.not_isEssential_of_isMulCommutative p _)
  | @comp _ _ _ φ₀ ψ₀ _ _ ih₁ ih₂ =>
    obtain ⟨α₁, hα₁, h₁⟩ := ih₁
    obtain ⟨α₂, hα₂, h₂⟩ := ih₂
    refine ⟨α₂ * α₁, mul_mem hα₂ hα₁, fun x ↦ ?_⟩
    change (ψ₀ (φ₀ x) : P) = (α₂ (α₁ ⟨x.1, trivial⟩) : P)
    rw [h₂ (φ₀ x)]
    have hsub : (⟨(φ₀ x : P), trivial⟩ : (⊤ : _root_.Subgroup P)) = α₁ ⟨x.1, trivial⟩ :=
      Subtype.ext (h₁ x)
    rw [hsub]

/-- **Burnside's Fusion Theorem**: in a `p`-saturated fusion system `ℱ` over an abelian `p`-group,
every `ℱ`-morphism is the restriction of a global automorphism `α ∈ ℱ.Aut ⊤`. -/
theorem IsSaturated.exists_hom_top_of_isMulCommutative [IsMulCommutative P]
    {ℱ : SubgroupFusion P} {p : ℕ} [Fact p.Prime] (hSat : ℱ.IsSaturated p)
    {Q R : _root_.Subgroup P} {φ : Q →* R} (hφ : ℱ.Hom Q R φ) :
    ∃ α ∈ ℱ.Aut ⊤, ∀ x : Q, (φ x : P) = (α ⟨x.1, trivial⟩ : P) :=
  exists_hom_top_of_isEssentialGenerated_of_isMulCommutative (hSat.isEssentialGenerated hφ)

/-- **Classical Burnside Fusion Theorem (subgroup morphisms)**: if `S` is an abelian Sylow
`p`-subgroup of a finite group `G`, then every `G`-conjugation morphism between subgroups of `S`
is induced by conjugation by an element of $N_G(S)$. -/
theorem burnside_fusion_sylow_hom {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) [IsMulCommutative S] {Q R : _root_.Subgroup S} {φ : Q →* R}
    (hφ : (SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)).Hom Q R φ) :
    ∃ n ∈ _root_.Subgroup.normalizer ((S : _root_.Subgroup G) : Set G),
      ∀ x : Q, (φ x : G) = n * (x : G) * n⁻¹ := by
  have hSat := SubgroupFusion.isSaturated_ofSubgroup_sylow S
  obtain ⟨α, hα, hα_eq⟩ := hSat.exists_hom_top_of_isMulCommutative hφ
  obtain ⟨g, hg⟩ := (SubgroupFusion.ofSubgroup_hom_iff (S : _root_.Subgroup G)).mp
    ((SubgroupFusion.mem_aut_iff _).mp hα)
  have hgN : g ∈ _root_.Subgroup.normalizer ((S : _root_.Subgroup G) : Set G) := by
    rw [_root_.Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ by rw [← hg ⟨⟨x, hx⟩, trivial⟩]; exact (α ⟨⟨x, hx⟩, trivial⟩).1.2,
      fun hgx ↦ ?_⟩
    let s : (⊤ : _root_.Subgroup S) := α.symm ⟨⟨g * x * g⁻¹, hgx⟩, trivial⟩
    have h1 : g * (s : G) * g⁻¹ = g * x * g⁻¹ := by rw [← hg s]; simp [s]
    have hx_eq : x = (s : G) := by
      have h2 : g⁻¹ * (g * (s : G) * g⁻¹) * g = g⁻¹ * (g * x * g⁻¹) * g := by rw [h1]
      simpa [mul_assoc] using h2.symm
    rw [hx_eq]; exact s.1.2
  exact ⟨g, hgN, fun x ↦ (congrArg Subtype.val (hα_eq x)).trans (hg ⟨x.1, trivial⟩)⟩

/-- **Classical Burnside Fusion Theorem (elements)**: if `S` is an abelian Sylow `p`-subgroup of a
finite group `G`, then any two elements of `S` that are `G`-conjugate are already
$N_G(S)$-conjugate. -/
theorem burnside_fusion_sylow_mem {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) [IsMulCommutative S] {x y : G} (hx : x ∈ (S : _root_.Subgroup G))
    (hy : y ∈ (S : _root_.Subgroup G)) {g : G} (hconj : g * x * g⁻¹ = y) :
    ∃ n ∈ _root_.Subgroup.normalizer ((S : _root_.Subgroup G) : Set G), n * x * n⁻¹ = y := by
  let Q : _root_.Subgroup S := _root_.Subgroup.zpowers ⟨x, hx⟩
  let R : _root_.Subgroup S := _root_.Subgroup.zpowers ⟨y, hy⟩
  have hpow_conj : ∀ k : ℤ, g * x ^ k * g⁻¹ = y ^ k := fun k ↦ by
    simpa [MulAut.conj_apply, hconj] using map_zpow (MulAut.conj g) x k
  have hmem : ∀ q : Q, g * (q : G) * g⁻¹ ∈ (S : _root_.Subgroup G) := fun ⟨q, hq⟩ ↦ by
    obtain ⟨k, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hq
    change g * x ^ k * g⁻¹ ∈ (S : _root_.Subgroup G)
    rw [hpow_conj k]; exact _root_.Subgroup.zpow_mem (S : _root_.Subgroup G) hy k
  have hmemR : ∀ q : Q, (⟨g * (q : G) * g⁻¹, hmem q⟩ : S) ∈ R := fun ⟨q, hq⟩ ↦ by
    obtain ⟨k, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hq
    exact _root_.Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (hpow_conj k).symm⟩
  let φ : Q →* R :=
    { toFun := fun q ↦ ⟨⟨g * (q : G) * g⁻¹, hmem q⟩, hmemR q⟩
      map_one' := Subtype.ext (Subtype.ext (by simp))
      map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (by
        change g * ((a : G) * (b : G)) * g⁻¹ = (g * (a : G) * g⁻¹) * (g * (b : G) * g⁻¹); group)) }
  obtain ⟨n, hnN, hn⟩ := burnside_fusion_sylow_hom S (φ := φ)
    ((SubgroupFusion.ofSubgroup_hom_iff (S : _root_.Subgroup G)).mpr ⟨g, fun _ ↦ rfl⟩)
  exact ⟨n, hnN, (hn ⟨⟨x, hx⟩, _root_.Subgroup.mem_zpowers _⟩).symm.trans hconj⟩

end Burnside

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for Burnside's Fusion Theorem: any Sylow $2$-subgroup $S$ of
`alternatingGroup (Fin 4)` is abelian of order $4$, its fusion system is $2$-saturated, every
morphism extends to a global automorphism in $\mathrm{Aut}_{\mathcal{F}}(\top)$, and $\top$ is
$2$-radical. -/
private theorem burnside_witness_alternatingGroup_fin_four
    (S : Sylow 2 (alternatingGroup (Fin 4))) :
    let ℱ := SubgroupFusion.ofSubgroup (S : _root_.Subgroup (alternatingGroup (Fin 4)))
    Nontrivial S ∧ IsMulCommutative S ∧ ℱ.IsSaturated 2 ∧ ℱ.IsRadical 2 ⊤ ∧
      ∀ ⦃Q R : _root_.Subgroup S⦄ ⦃φ : Q →* R⦄, ℱ.Hom Q R φ →
        ∃ α ∈ ℱ.Aut ⊤, ∀ x : Q, (φ x : S) = (α ⟨x.1, trivial⟩ : S) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA4card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hScard : Nat.card S = 4 := by
    have hmul := _root_.Subgroup.card_mul_index (S : _root_.Subgroup (alternatingGroup (Fin 4)))
    rw [hA4card] at hmul
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).mp S.isPGroup
    have hndvd : ¬ 2 ∣ (S : _root_.Subgroup (alternatingGroup (Fin 4))).index :=
      Sylow.not_dvd_index S
    rw [hk] at hmul
    have hk_le : k ≤ 2 := by
      by_contra h
      have : 8 ∣ 12 := dvd_trans (pow_dvd_pow 2 (show 3 ≤ k by omega)) ⟨_, hmul.symm⟩
      omega
    have hk_eq : k = 2 := by
      interval_cases k
      · simp at hmul; omega
      · simp at hmul; omega
      · rfl
    rw [hk, hk_eq]; rfl
  have hnt : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcomm : IsMulCommutative S :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hScard]; rfl)
  have hSat := SubgroupFusion.isSaturated_ofSubgroup_sylow S
  exact ⟨hnt, hcomm, hSat, hSat.isRadical_top, fun _ _ _ hφ ↦
    hSat.exists_hom_top_of_isMulCommutative hφ⟩

private def d8SubgroupPermFinFour : _root_.Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ : Equiv.Perm (Fin 4) | ∀ i : Fin 4, σ (i + 2) = σ i + 2}
  one_mem' _ := rfl
  mul_mem' {a b} hσ hτ i := by
    change a (b (i + 2)) = a (b i) + 2
    rw [hτ i, hσ (b i)]
  inv_mem' {σ} hσ i := by
    apply σ.injective
    have h1 : σ (σ⁻¹ (i + 2)) = i + 2 := σ.apply_symm_apply (i + 2)
    have h2 : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    rw [h1, hσ (σ⁻¹ i), h2]

private def v4SubgroupPermFinFour : _root_.Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ : Equiv.Perm (Fin 4) | Equiv.Perm.sign σ = 1 ∧ σ ^ 2 = 1}
  one_mem' := ⟨map_one _, one_pow 2⟩
  mul_mem' := by intro a b ha hb; revert a b ha hb; decide
  inv_mem' := by intro a ha; revert a ha; decide

private instance instDecidableMemD8PermFinFour : DecidablePred (· ∈ d8SubgroupPermFinFour) :=
  fun σ ↦ inferInstanceAs (Decidable (∀ i : Fin 4, σ (i + 2) = σ i + 2))

private instance instDecidableMemV4PermFinFour : DecidablePred (· ∈ v4SubgroupPermFinFour) :=
  fun σ ↦ inferInstanceAs (Decidable (Equiv.Perm.sign σ = 1 ∧ σ ^ 2 = 1))

/-- Positive `[Nontrivial]` witness for Alperin's Fusion Theorem and `IsEssential` / `IsRadical` on
a non-abelian $2$-group: inside `Equiv.Perm (Fin 4)`, the dihedral Sylow $2$-subgroup $D_8$ is
non-abelian of order $8$, its fusion system $\mathcal{F}$ is $2$-saturated, every morphism is
essentially generated, and the Klein four-subgroup $V_4 < D_8$ is both $\mathcal{F}$-essential and
$\mathcal{F}$-radical. -/
private theorem alperin_essential_witness_perm_fin_four :
    ∃ (S : Sylow 2 (Equiv.Perm (Fin 4))) (Q : _root_.Subgroup S),
      let ℱ := SubgroupFusion.ofSubgroup (S : _root_.Subgroup (Equiv.Perm (Fin 4)))
      ¬ IsMulCommutative S ∧ ℱ.IsSaturated 2 ∧ ℱ.IsEssential 2 Q ∧ ℱ.IsRadical 2 Q ∧
        ∀ ⦃A B : _root_.Subgroup S⦄ ⦃φ : A →* B⦄, ℱ.Hom A B φ → ℱ.IsEssentialGenerated 2 φ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD8_card : Nat.card d8SubgroupPermFinFour = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have hV4_card : Nat.card v4SubgroupPermFinFour = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hS4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; decide
  have hD8_p : IsPGroup 2 d8SubgroupPermFinFour :=
    IsPGroup.of_card (n := 3) (by simpa using hD8_card)
  have hD8_idx : ¬ 2 ∣ d8SubgroupPermFinFour.index := by
    have hmul := _root_.Subgroup.card_mul_index d8SubgroupPermFinFour
    rw [hD8_card, hS4_card] at hmul; omega
  let S : Sylow 2 (Equiv.Perm (Fin 4)) := hD8_p.toSylow hD8_idx
  let ℱ := SubgroupFusion.ofSubgroup (S : _root_.Subgroup (Equiv.Perm (Fin 4)))
  let Q : _root_.Subgroup S :=
    v4SubgroupPermFinFour.subgroupOf (S : _root_.Subgroup (Equiv.Perm (Fin 4)))
  have hV4_le_D8 : v4SubgroupPermFinFour ≤ d8SubgroupPermFinFour :=
    show ∀ x : Equiv.Perm (Fin 4), x ∈ v4SubgroupPermFinFour → x ∈ d8SubgroupPermFinFour by decide
  have hV4_norm : v4SubgroupPermFinFour.Normal :=
    ⟨fun n hn g ↦ ⟨by simp [map_mul, map_inv, hn.1], by
      calc (g * n * g⁻¹) ^ 2 = g * n ^ 2 * g⁻¹ := by rw [sq, sq]; group
        _ = g * 1 * g⁻¹ := by rw [hn.2]
        _ = 1 := by group⟩⟩
  have hnot_comm : ¬ IsMulCommutative S := fun hcomm ↦ by
    have h1 : Equiv.swap (0 : Fin 4) 2 ∈ d8SubgroupPermFinFour := by decide
    have h2 : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈ d8SubgroupPermFinFour := by decide
    have heq : Equiv.swap (0 : Fin 4) 2 * (Equiv.swap 0 1 * Equiv.swap 2 3) =
        (Equiv.swap 0 1 * Equiv.swap 2 3) * Equiv.swap 0 2 :=
      congrArg Subtype.val ((isMulCommutative_iff.mp hcomm) ⟨_, h1⟩ ⟨_, h2⟩)
    exact (by decide : Equiv.swap (0 : Fin 4) 2 * (Equiv.swap 0 1 * Equiv.swap 2 3) ≠
        (Equiv.swap 0 1 * Equiv.swap 2 3) * Equiv.swap 0 2) heq
  have hSat : ℱ.IsSaturated 2 := SubgroupFusion.isSaturated_ofSubgroup_sylow S
  have hQ_card : Nat.card Q = 4 := by
    have hbij : Function.Bijective (fun x : Q ↦ (⟨x.1.1, x.2⟩ : v4SubgroupPermFinFour)) :=
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : v4SubgroupPermFinFour ↦ z.1) hab)),
      fun y ↦ ⟨⟨⟨y.1, hV4_le_D8 y.2⟩, y.2⟩, rfl⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).trans hV4_card
  have hQ_lt : Q < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have h1 : Nat.card Q = 8 := by
      rw [htop, Nat.card_congr (_root_.Subgroup.topEquiv (G := S)).toEquiv]; exact hD8_card
    omega
  have hconj_eq : ∀ R : _root_.Subgroup S, ℱ.IsConjugate Q R → R = Q := fun R hQR ↦ by
    obtain ⟨g, hg⟩ := (SubgroupFusion.ofSubgroup_isConjugate_iff _).mp hQR
    ext x
    have hxmap : x ∈ R ↔ (x : Equiv.Perm (Fin 4)) ∈ R.map (S : _root_.Subgroup _).subtype :=
      ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx) ▸ hy⟩
    have hQmap : Q.map (S : _root_.Subgroup _).subtype = v4SubgroupPermFinFour := by
      ext y; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.coe_subtype]
      exact ⟨fun ⟨_, hz, hyz⟩ ↦ hyz ▸ hz, fun hy ↦ ⟨⟨y, hV4_le_D8 hy⟩, hy, rfl⟩⟩
    rw [hxmap, hg, hQmap, _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    exact ⟨fun h ↦ by
        have h1 := hV4_norm.conj_mem _ h g
        have h2 : g * (g⁻¹ * (x : Equiv.Perm (Fin 4)) * g) * g⁻¹ = (x : Equiv.Perm (Fin 4)) := by
          group
        change (x : Equiv.Perm (Fin 4)) ∈ v4SubgroupPermFinFour
        rw [← h2]; exact h1,
      fun h ↦ hV4_norm.conj_mem' _ h g⟩
  have hCent : ℱ.IsCentric Q := fun R hQR ↦ by
    rw [hconj_eq R hQR]
    intro x hx
    have hcent_le : ∀ g : Equiv.Perm (Fin 4),
        (∀ v ∈ v4SubgroupPermFinFour, v * g = g * v) → g ∈ v4SubgroupPermFinFour := by decide
    exact hcent_le x.1 fun v hv ↦ congrArg Subtype.val
      (_root_.Subgroup.mem_centralizer_iff.mp hx ⟨v, hV4_le_D8 hv⟩ hv)
  have hfn : ℱ.IsFullyNormalized Q := fun R hQR ↦ by rw [hconj_eq R hQR]
  have hV4_comm : ∀ a ∈ v4SubgroupPermFinFour, ∀ b ∈ v4SubgroupPermFinFour, a * b = b * a := by
    decide
  have hinn_bot : (innSubgroup Q).subgroupOf (ℱ.Aut Q) = ⊥ :=
    eq_bot_iff.mpr fun α ⟨q, hq⟩ ↦ Subtype.ext (MulEquiv.ext fun x ↦ by
      have h1 : α.1 x = MulAut.conj q x := (congrArg (fun f : MulAut Q ↦ f x) hq).symm
      rw [h1, MulAut.conj_apply]
      apply Subtype.ext; apply Subtype.ext
      change q.1.1 * x.1.1 * q.1.1⁻¹ = x.1.1
      rw [hV4_comm q.1.1 q.2 x.1.1 x.2, mul_inv_cancel_right])
  have hOutEquiv : ℱ.Out Q ≃* ℱ.Aut Q :=
    (QuotientGroup.quotientMulEquivOfEq hinn_bot).trans (QuotientGroup.quotientBot (G := ℱ.Aut Q))
  have hSE_aut : HasStronglyPEmbeddedSubgroup 2 (ℱ.Aut Q) := by
    let c : Equiv.Perm (Fin 4) →* ℱ.Aut Q :=
      { toFun := fun g ↦
          let f : MulAut Q :=
            { toFun := fun x ↦ ⟨⟨g * x.1.1 * g⁻¹, hV4_le_D8 (hV4_norm.conj_mem _ x.2 g)⟩,
                hV4_norm.conj_mem _ x.2 g⟩
              invFun := fun x ↦ ⟨⟨g⁻¹ * x.1.1 * g, hV4_le_D8 (hV4_norm.conj_mem' _ x.2 g)⟩,
                hV4_norm.conj_mem' _ x.2 g⟩
              left_inv := fun x ↦ Subtype.ext (Subtype.ext (by group))
              right_inv := fun x ↦ Subtype.ext (Subtype.ext (by group))
              map_mul' := fun x y ↦ Subtype.ext (Subtype.ext (by
                change g * (x.1.1 * y.1.1) * g⁻¹ = (g * x.1.1 * g⁻¹) * (g * y.1.1 * g⁻¹); group)) }
          ⟨f, (ℱ.mem_aut_iff).mpr ((SubgroupFusion.ofSubgroup_hom_iff _).mpr ⟨g, fun _ ↦ rfl⟩)⟩
        map_one' := Subtype.ext (MulEquiv.ext fun x ↦ Subtype.ext (Subtype.ext (by
          change 1 * x.1.1 * 1⁻¹ = x.1.1; group)))
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (MulEquiv.ext fun x ↦ Subtype.ext (Subtype.ext (by
          change (g₁ * g₂) * x.1.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1.1 * g₂⁻¹) * g₁⁻¹; group))) }
    have hc_surj : Function.Surjective c := fun α ↦ by
      obtain ⟨g, hg⟩ := (SubgroupFusion.ofSubgroup_hom_iff _).mp ((ℱ.mem_aut_iff).mp α.2)
      exact ⟨g, Subtype.ext (MulEquiv.ext fun x ↦ Subtype.ext (Subtype.ext (hg x).symm))⟩
    have hc_ker : c.ker = v4SubgroupPermFinFour := by
      ext g; rw [MonoidHom.mem_ker]
      refine ⟨fun hg ↦ ?_, fun hg ↦ Subtype.ext (MulEquiv.ext fun x ↦ Subtype.ext (Subtype.ext (by
        change g * x.1.1 * g⁻¹ = x.1.1
        rw [hV4_comm g hg x.1.1 x.2, mul_inv_cancel_right])))⟩
      have hcent_le : ∀ x : Equiv.Perm (Fin 4),
          (∀ v ∈ v4SubgroupPermFinFour, v * x = x * v) → x ∈ v4SubgroupPermFinFour := by decide
      refine hcent_le g fun v hv ↦ ?_
      have h1 : g * v * g⁻¹ = v :=
        congrArg (fun α : ℱ.Aut Q ↦ (α.1 ⟨⟨v, hV4_le_D8 hv⟩, hv⟩ : Equiv.Perm (Fin 4))) hg
      calc v * g = (g * v * g⁻¹) * g := by rw [h1]
        _ = g * v := by group
    have haut_card : Nat.card (ℱ.Aut Q) = 6 := by
      have h1 := _root_.Subgroup.card_mul_index c.ker
      have h2 : c.ker.index = Nat.card (ℱ.Aut Q) := by
        rw [_root_.Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective c hc_surj).toEquiv
      rw [h2, hc_ker, hV4_card, hS4_card] at h1; omega
    let M : _root_.Subgroup (ℱ.Aut Q) := d8SubgroupPermFinFour.map c
    have hM_comap : M.comap c = d8SubgroupPermFinFour := by
      ext g; simp only [M, _root_.Subgroup.mem_comap, _root_.Subgroup.mem_map]
      refine ⟨fun ⟨d, hd, hdg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
      have hker : d⁻¹ * g ∈ v4SubgroupPermFinFour := hc_ker ▸ (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hdg, inv_mul_cancel])
      have : g = d * (d⁻¹ * g) := by group
      rw [this]; exact mul_mem hd (hV4_le_D8 hker)
    have hM_card : Nat.card M = 2 := by
      let cD8 : d8SubgroupPermFinFour →* M :=
        MonoidHom.codRestrict (c.comp d8SubgroupPermFinFour.subtype) M (fun x ↦ ⟨x.1, x.2, rfl⟩)
      have hcD8_surj : Function.Surjective cD8 := fun ⟨_, d, hd, hdy⟩ ↦ ⟨⟨d, hd⟩, Subtype.ext hdy⟩
      have hcD8_ker_card : Nat.card cD8.ker = 4 := by
        have hbij : Function.Bijective (fun x : cD8.ker ↦
            (⟨x.1.1, hc_ker ▸ (congrArg Subtype.val x.2 : c x.1.1 = 1)⟩ : v4SubgroupPermFinFour)) :=
          ⟨fun a b hab ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : v4SubgroupPermFinFour ↦ z.1) hab)),
          fun y ↦ ⟨⟨⟨y.1, hV4_le_D8 y.2⟩, by
            change cD8 ⟨y.1, hV4_le_D8 y.2⟩ = 1
            apply Subtype.ext
            change c y.1 = 1
            rw [← MonoidHom.mem_ker, hc_ker]
            exact y.2⟩, rfl⟩⟩
        exact (Nat.card_congr (Equiv.ofBijective _ hbij)).trans hV4_card
      have h1 := _root_.Subgroup.card_mul_index cD8.ker
      have h2 : cD8.ker.index = Nat.card M := by
        rw [_root_.Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective cD8 hcD8_surj).toEquiv
      rw [h2, hcD8_ker_card, hD8_card] at h1; omega
    have hM_lt : M < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have : Nat.card M = 6 := by
        rw [htop, Nat.card_congr (_root_.Subgroup.topEquiv (G := ℱ.Aut Q)).toEquiv, haut_card]
      omega
    refine (hasStronglyPEmbeddedSubgroup_iff_of_finite 2 (ℱ.Aut Q)).mpr
      ⟨M, hM_lt, by rw [hM_card], fun β hβM hdvd ↦ ?_⟩
    have hle2 : Nat.card ↥(M ⊓ (MulAut.conj β • M)) ≤ 2 :=
      le_trans (_root_.Subgroup.card_le_of_le inf_le_left) (le_of_eq hM_card)
    have hpos : 0 < Nat.card ↥(M ⊓ (MulAut.conj β • M)) := Nat.card_pos
    have heq2 : Nat.card ↥(M ⊓ (MulAut.conj β • M)) = 2 := by
      obtain ⟨k, hk⟩ := hdvd; omega
    have hinf_eq : M ⊓ (MulAut.conj β • M) = M :=
      _root_.Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hM_card, heq2])
    have hM_le : M ≤ MulAut.conj β • M := by
      have hsub : M ⊓ (MulAut.conj β • M) ≤ MulAut.conj β • M := inf_le_right
      rwa [hinf_eq] at hsub
    obtain ⟨g, rfl⟩ := hc_surj β
    have hg_not_D8 : g ∉ d8SubgroupPermFinFour := fun hg ↦ hβM ⟨g, hg, rfl⟩
    have hg_norm : ∀ d ∈ d8SubgroupPermFinFour, g⁻¹ * d * g ∈ d8SubgroupPermFinFour := fun d hd ↦ by
      have h1 : c d ∈ MulAut.conj (c g) • M := hM_le ⟨d, hd, rfl⟩
      rw [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
      have h2 : c (g⁻¹ * d * g) ∈ M := by simpa [MulAut.conj_apply, map_mul, map_inv] using h1
      exact hM_comap ▸ h2
    have hself_norm : ∀ x : Equiv.Perm (Fin 4),
        (∀ d ∈ d8SubgroupPermFinFour, x⁻¹ * d * x ∈ d8SubgroupPermFinFour) →
        x ∈ d8SubgroupPermFinFour := by decide
    exact hg_not_D8 (hself_norm g hg_norm)
  have hEss : ℱ.IsEssential 2 Q :=
    ⟨hQ_lt, hCent, hfn, (HasStronglyPEmbeddedSubgroup.congr hOutEquiv 2).mpr hSE_aut⟩
  exact ⟨S, Q, hnot_comm, hSat, hEss, hEss.isRadical, fun _ _ _ hφ ↦
    hSat.isEssentialGenerated hφ⟩

/-- Negative `[Nontrivial]` witness for `IsRadical`: in the non-saturated universal fusion system
on `Multiplicative (ZMod 4)`, the top subgroup `⊤` is not $2$-radical. -/
private theorem not_isRadical_top_universal_zmod_four :
    ¬ (SubgroupFusion.universal (Multiplicative (ZMod 4))).IsRadical 2 ⊤ := by
  let P := Multiplicative (ZMod 4)
  let ℱ := SubgroupFusion.universal P
  rw [isRadical_iff]
  intro hbot
  let invAut : MulAut (⊤ : _root_.Subgroup P) :=
    { toFun := fun x ↦ ⟨x.1⁻¹, trivial⟩
      invFun := fun x ↦ ⟨x.1⁻¹, trivial⟩
      left_inv := fun x ↦ Subtype.ext (inv_inv x.1)
      right_inv := fun x ↦ Subtype.ext (inv_inv x.1)
      map_mul' := fun x y ↦ Subtype.ext (by simp [mul_comm]) }
  have hinv_mem : invAut ∈ ℱ.Aut ⊤ :=
    (mem_aut_iff ℱ).mpr ((universal_hom_iff).mpr invAut.injective)
  have hinv_ne : invAut ≠ 1 := fun h ↦ (by decide : (-1 : ZMod 4) ≠ 1) (by
    have h1 := congrArg (fun α : MulAut (⊤ : _root_.Subgroup P) ↦
      Multiplicative.toAdd (α ⟨Multiplicative.ofAdd (1 : ZMod 4), trivial⟩).1) h
    change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ =
      Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 4)) at h1
    simpa using h1)
  have hcard_aut : Nat.card (ℱ.Aut ⊤) = 2 := by
    let g₁ : (⊤ : _root_.Subgroup P) := ⟨Multiplicative.ofAdd (1 : ZMod 4), trivial⟩
    have hle : Nat.card (ℱ.Aut ⊤) ≤ 2 := by
      have hinj : Function.Injective (fun α : ℱ.Aut ⊤ ↦ (α.1 g₁).1) := fun α β h ↦ by
        apply Subtype.ext; apply MulEquiv.ext; intro ⟨x, _⟩; apply Subtype.ext
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, Multiplicative.ofAdd (k : ZMod 4) = x :=
          ⟨(Multiplicative.toAdd x).val, by simp⟩
        have hpow : (⟨Multiplicative.ofAdd (k : ZMod 4), trivial⟩ : (⊤ : _root_.Subgroup P)) =
            g₁ ^ k := by
          apply Subtype.ext
          change Multiplicative.ofAdd (k : ZMod 4) = (Multiplicative.ofAdd (1 : ZMod 4)) ^ k
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        rw [hpow, map_pow, map_pow]; exact congrArg (fun z : P ↦ z ^ k) h
      have hrange : ∀ α : ℱ.Aut ⊤, (α.1 g₁).1 = Multiplicative.ofAdd 1 ∨
          (α.1 g₁).1 = Multiplicative.ofAdd 3 := fun α ↦ by
        have hne2 : (α.1 g₁).1 ^ 2 ≠ 1 := fun hsq ↦ by
          have h1 : α.1 (g₁ ^ 2) = 1 := by rw [map_pow]; exact Subtype.ext hsq
          have h2 : g₁ ^ 2 = 1 := α.1.injective (h1.trans (map_one α.1).symm)
          have h3 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := congrArg Subtype.val h2
          exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1) h3
        have hcases : ∀ z : ZMod 4, (Multiplicative.ofAdd z) ^ 2 ≠ 1 → z = 1 ∨ z = 3 := by decide
        rcases hcases (Multiplicative.toAdd (α.1 g₁).1) (by simpa using hne2) with h1 | h3
        · left; exact (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd h1)
        · right; exact (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd h3)
      have hinj2 : Function.Injective (fun α : ℱ.Aut ⊤ ↦
          decide ((α.1 g₁).1 = Multiplicative.ofAdd 1)) := fun α β h ↦ hinj (by
        rcases hrange α with ha | ha <;> rcases hrange β with hb | hb
        · exact ha.trans hb.symm
        · dsimp only at h; rw [ha, hb] at h; exact absurd h (by decide)
        · dsimp only at h; rw [ha, hb] at h; exact absurd h (by decide)
        · exact ha.trans hb.symm)
      exact le_trans (Nat.card_le_card_of_injective _ hinj2) (by simp)
    have hge : 2 ≤ Nat.card (ℱ.Aut ⊤) := Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨invAut, hinv_mem⟩, 1, fun h ↦ hinv_ne (congrArg Subtype.val h)⟩
    omega
  have hinn_bot : (innSubgroup (⊤ : _root_.Subgroup P)).subgroupOf (ℱ.Aut ⊤) = ⊥ :=
    eq_bot_iff.mpr fun α ⟨q, hq⟩ ↦ Subtype.ext (MulEquiv.ext fun x ↦ by
      have h1 : α.1 x = MulAut.conj q x :=
        (congrArg (fun f : MulAut (⊤ : _root_.Subgroup P) ↦ f x) hq).symm
      rw [h1, MulAut.conj_apply]
      apply Subtype.ext; change q.1 * x.1 * q.1⁻¹ =
        x.1; rw [mul_comm q.1 x.1, mul_inv_cancel_right])
  have hcard_out : Nat.card (ℱ.Out ⊤) = 2 := by
    rw [(_root_.Subgroup.index_eq_card _).symm, hinn_bot, _root_.Subgroup.index_bot, hcard_aut]
  have hp_out : IsPGroup 2 (ℱ.Out ⊤) := IsPGroup.of_card (n := 1) (by simpa using hcard_out)
  rw [_root_.Subgroup.pCore_eq_top_iff.mpr hp_out] at hbot
  have h1 : Nat.card (ℱ.Out ⊤) = 1 := by
    have := _root_.Subgroup.card_bot (G := ℱ.Out ⊤)
    rw [← hbot, Nat.card_congr (_root_.Subgroup.topEquiv (G := ℱ.Out ⊤)).toEquiv] at this
    exact this
  omega

/-- Negative `[Nontrivial]` witness for Burnside's and Alperin's Fusion Theorems without
saturation: on the abelian $2$-group $P = C_4 \times C_2$, the universal fusion system contains a
morphism $\varphi : \langle (2, 0) \rangle \to \langle (0, 1) \rangle$ that does not extend to
$\mathrm{Aut}_{\mathcal{F}}(\top)$ and is not essentially generated. -/
private theorem not_burnside_universal_zmod_four_prod_two :
    let P := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
    let ℱ := SubgroupFusion.universal P
    ∃ (Q R : _root_.Subgroup P) (φ : Q →* R),
      ℱ.Hom Q R φ ∧
      (¬ ∃ α ∈ ℱ.Aut ⊤, ∀ x : Q, (φ x : P) = (α ⟨x.1, trivial⟩ : P)) ∧
      ¬ ℱ.IsEssentialGenerated 2 φ ∧
      ¬ ℱ.IsSaturated 2 := by
  let P := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  let ℱ := SubgroupFusion.universal P
  let a : P := (Multiplicative.ofAdd (2 : ZMod 4), 1)
  let b : P := (1, Multiplicative.ofAdd (1 : ZMod 2))
  let Q : _root_.Subgroup P := _root_.Subgroup.zpowers a
  let R : _root_.Subgroup P := _root_.Subgroup.zpowers b
  have ha2 : a ^ 2 = 1 := by decide
  have hb2 : b ^ 2 = 1 := by decide
  have ha_ne : a ≠ 1 := by decide
  have hb_ne : b ≠ 1 := by decide
  have hQmem : ∀ x : P, x ∈ Q ↔ x = 1 ∨ x = a := fun x ↦ by
    refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [one_mem _, _root_.Subgroup.mem_zpowers _]⟩
    obtain ⟨k, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hx
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, zpow_ofNat, ha2, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, ha2, one_zpow, one_mul, zpow_one]
  let φ : Q →* R :=
    { toFun := fun x ↦ if x.1 = 1 then 1 else ⟨b, _root_.Subgroup.mem_zpowers b⟩
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rcases (hQmem x.1).mp x.2 with hx | hx <;> rcases (hQmem y.1).mp y.2 with hy | hy
        · simp [hx, hy]
        · simp [hx, hy, ha_ne]
        · simp [hx, hy, ha_ne]
        · have hmul : (x * y : Q).1 = 1 := by
            change x.1 * y.1 = 1; rw [hx, hy, ← sq]; exact ha2
          simp only [hx, hy, ha_ne, ↓reduceIte, hmul]
          apply Subtype.ext; change (1 : P) = b * b; rw [← sq, hb2] }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    apply Subtype.ext
    rcases (hQmem x.1).mp x.2 with hx | hx <;> rcases (hQmem y.1).mp y.2 with hy | hy
    · exact hx.trans hy.symm
    · exfalso
      have h1 : (φ x : P) = (φ y : P) := congrArg (fun z : R ↦ z.1) hxy
      have hfx : φ x = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hx h
      have hfy : φ y = ⟨b, _root_.Subgroup.mem_zpowers b⟩ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (hy.symm ▸ ha_ne)
      rw [hfx, hfy] at h1
      exact hb_ne h1.symm
    · exfalso
      have h1 : (φ x : P) = (φ y : P) := congrArg (fun z : R ↦ z.1) hxy
      have hfx : φ x = ⟨b, _root_.Subgroup.mem_zpowers b⟩ :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (hx.symm ▸ ha_ne)
      have hfy : φ y = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hy h
      rw [hfx, hfy] at h1
      exact hb_ne h1
    · exact hx.trans hy.symm
  have hφ_hom : ℱ.Hom Q R φ := (universal_hom_iff).mpr hφ_inj
  have hno_ext : ¬ ∃ α ∈ ℱ.Aut ⊤, ∀ x : Q, (φ x : P) = (α ⟨x.1, trivial⟩ : P) := by
    rintro ⟨α, _, hα⟩
    have ha_val : (α ⟨a, trivial⟩ : P) = b := by
      have h1 := (hα ⟨a, _root_.Subgroup.mem_zpowers a⟩).symm
      simpa [φ, ha_ne] using h1
    let g : P := (Multiplicative.ofAdd (1 : ZMod 4), 1)
    have hgsq : g ^ 2 = a := by decide
    have hsq_b : (α ⟨g, trivial⟩ : P) ^ 2 = b := by
      have h1 : (α ⟨g, trivial⟩) ^ 2 = α ⟨a, trivial⟩ := by
        rw [← map_pow]; exact congrArg α (Subtype.ext hgsq)
      exact (congrArg Subtype.val h1).trans ha_val
    have h2 : Multiplicative.toAdd (α ⟨g, trivial⟩ : P).2 +
        Multiplicative.toAdd (α ⟨g, trivial⟩ : P).2 = (1 : ZMod 2) := by
      have hv := congrArg (fun z : P ↦ Multiplicative.toAdd z.2) hsq_b
      rw [sq, Prod.snd_mul, toAdd_mul] at hv
      simpa [b] using hv
    have hv0 : ∀ v : ZMod 2, v + v = 0 := by decide
    exact (by decide : (0 : ZMod 2) ≠ 1) ((hv0 _).symm.trans h2)
  have hno_gen : ¬ ℱ.IsEssentialGenerated 2 φ := fun hgen ↦
    hno_ext (exists_hom_top_of_isEssentialGenerated_of_isMulCommutative hgen)
  have hno_sat : ¬ ℱ.IsSaturated 2 := fun hSat ↦
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    hno_gen (hSat.isEssentialGenerated hφ_hom)
  exact ⟨Q, R, φ, hφ_hom, hno_ext, hno_gen, hno_sat⟩

end Witnesses

end SubgroupFusion

end PaperLib
