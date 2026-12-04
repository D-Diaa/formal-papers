module

public import PaperLib.GroupTheory.PGroup.SubgroupFusion.Basic
public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Saturated Fusion Categories, Puig's Sylow Theorem, and Structural Subgroups

Saturation theory, realizability, and structural subgroup predicates for fusion categories over
arbitrary multiplicative groups $P$ following Aschbacher--Kessar--Oliver, Craven, and Puig.

## Main definitions

- `PaperLib.SubgroupFusion.IsFullyCentralized`, `PaperLib.SubgroupFusion.IsFullyNormalized`,
  `PaperLib.SubgroupFusion.IsFullyAutomized`, `PaperLib.SubgroupFusion.receptiveNormalizer`,
  `PaperLib.SubgroupFusion.IsReceptive`, `PaperLib.SubgroupFusion.IsSaturated`:
  saturation axioms and the receptive normalizer.
- `PaperLib.SubgroupFusion.IsRealizable`, `PaperLib.SubgroupFusion.IsExotic`:
  realizability and exoticity of fusion systems.
- `PaperLib.SubgroupFusion.IsStronglyClosed`, `PaperLib.SubgroupFusion.IsReductionSimple`,
  `PaperLib.SubgroupFusion.IsCentric`, `PaperLib.HasStronglyPEmbeddedSubgroup`,
  `PaperLib.SubgroupFusion.IsEssential`:
  strongly closed, reduction-simple, centric, strongly $p$-embedded, and essential subgroups.

## Main results

- `PaperLib.SubgroupFusion.isReceptive_iff_exists_hom_top`,
  `PaperLib.SubgroupFusion.IsSaturated.congr`:
  equivalent receptivity characterization and isomorphism invariance of saturation.
- `PaperLib.SubgroupFusion.isSaturated_ofSubgroup_sylow`:
  Puig's unconditional Sylow saturation theorem for Sylow $p$-subgroups of finite groups.
- `PaperLib.SubgroupFusion.isRealizable_iff_exists_group`,
  `PaperLib.SubgroupFusion.IsRealizable.congr`,
  `PaperLib.SubgroupFusion.IsRealizable.isSaturated`,
  `PaperLib.SubgroupFusion.IsExotic.congr`,
  `PaperLib.SubgroupFusion.IsRealizable.not_isExotic`:
  universe independence, saturation of realizable systems, and non-exoticity of realizable systems.
- `PaperLib.SubgroupFusion.IsStronglyClosed.normal`,
  `PaperLib.SubgroupFusion.IsStronglyClosed.mem_of_ofGroupHom_conj`,
  `PaperLib.SubgroupFusion.IsStronglyClosed.congr`,
  `PaperLib.SubgroupFusion.IsReductionSimple.congr`,
  `PaperLib.SubgroupFusion.IsCentric.congr`,
  `PaperLib.HasStronglyPEmbeddedSubgroup.congr`,
  `PaperLib.SubgroupFusion.IsEssential.congr`:
  normality, conjugation closure, and isomorphism invariance of structural subgroup predicates.
- Positive and negative `[Nontrivial]` witnesses on `Multiplicative (ZMod p)`,
  `Multiplicative (ZMod p) × Multiplicative (ZMod p)`, and
  `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`.

## References

- M. Aschbacher, R. Kessar, and B. Oliver, *Fusion Systems in Algebra and Topology*,
  London Math. Soc. Lecture Note Ser. 391, Cambridge Univ. Press, 2011,
  doi:10.1017/cbo9781139003841.
- C. Broto, R. Levi, and B. Oliver, *The homotopy theory of fusion systems*, J. Amer. Math. Soc.
  16 (2003), 779–856, doi:10.1090/s0894-0347-03-00434-x.
- D. A. Craven, *The Theory of Fusion Systems*, Cambridge Stud. Adv. Math. 131, Cambridge Univ.
  Press, 2011, doi:10.1017/cbo9780511794506.
- L. Puig, *Frobenius categories*, J. Algebra 303 (2006), 309–357,
  doi:10.1016/j.jalgebra.2006.01.023.
-/

public section

open scoped Pointwise

universe u v w

namespace PaperLib

namespace SubgroupFusion

/-! ### Saturation Predicates -/

section Saturation

variable {P : Type u} [Group P]

/-- `Q ≤ P` is fully `ℱ`-centralized if `|C_P(R)| ≤ |C_P(Q)|` for every `ℱ`-conjugate `R`. -/
@[expose] def IsFullyCentralized (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : Prop :=
  ∀ R : _root_.Subgroup P, ℱ.IsConjugate Q R →
    ENat.card (_root_.Subgroup.centralizer (R : Set P)) ≤
      ENat.card (_root_.Subgroup.centralizer (Q : Set P))

/-- Definitional unfolding of `ℱ.IsFullyCentralized Q`. -/
theorem isFullyCentralized_def (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.IsFullyCentralized Q ↔ ∀ R : _root_.Subgroup P, ℱ.IsConjugate Q R →
      ENat.card (_root_.Subgroup.centralizer (R : Set P)) ≤
        ENat.card (_root_.Subgroup.centralizer (Q : Set P)) := Iff.rfl

/-- `Q ≤ P` is fully `ℱ`-normalized if `|N_P(R)| ≤ |N_P(Q)|` for every `ℱ`-conjugate `R`. -/
@[expose] def IsFullyNormalized (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : Prop :=
  ∀ R : _root_.Subgroup P, ℱ.IsConjugate Q R →
    ENat.card (_root_.Subgroup.normalizer (R : Set P)) ≤
      ENat.card (_root_.Subgroup.normalizer (Q : Set P))

/-- Definitional unfolding of `ℱ.IsFullyNormalized Q`. -/
theorem isFullyNormalized_def (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.IsFullyNormalized Q ↔ ∀ R : _root_.Subgroup P, ℱ.IsConjugate Q R →
      ENat.card (_root_.Subgroup.normalizer (R : Set P)) ≤
        ENat.card (_root_.Subgroup.normalizer (Q : Set P)) := Iff.rfl

/-- `Q ≤ P` is fully `ℱ`-automized (at `p`) if `Aut_P(Q)` is a Sylow `p`-subgroup of `Aut_ℱ(Q)`. -/
@[expose] def IsFullyAutomized (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) : Prop :=
  IsPGroup p ((ℱ.autP Q).subgroupOf (ℱ.Aut Q)) ∧ ¬ p ∣ ((ℱ.autP Q).subgroupOf (ℱ.Aut Q)).index

/-- Definitional unfolding of `ℱ.IsFullyAutomized p Q`. -/
theorem isFullyAutomized_def (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsFullyAutomized p Q ↔ IsPGroup p ((ℱ.autP Q).subgroupOf (ℱ.Aut Q)) ∧
      ¬ p ∣ ((ℱ.autP Q).subgroupOf (ℱ.Aut Q)).index := Iff.rfl

/-- The subgroup $N_\varphi = \{x \in N_P(R) \mid \varphi \circ c_x \circ \varphi^{-1} \in
\mathrm{Aut}_P(Q)\}$ associated to $\varphi : R \xrightarrow{\sim} Q$. -/
@[expose] def receptiveNormalizer (ℱ : SubgroupFusion P) {R Q : _root_.Subgroup P} (φ : R ≃* Q) :
    _root_.Subgroup P :=
  (((ℱ.autP Q).comap (MulAut.congr φ).toMonoidHom).comap
    (Subgroup.normalizerConjHom R)).map (_root_.Subgroup.normalizer (R : Set P)).subtype

/-- Membership characterization for `ℱ.receptiveNormalizer φ`. -/
theorem mem_receptiveNormalizer_iff (ℱ : SubgroupFusion P) {R Q : _root_.Subgroup P} (φ : R ≃* Q)
    (x : P) : x ∈ ℱ.receptiveNormalizer φ ↔ ∃ hx : x ∈ _root_.Subgroup.normalizer (R : Set P),
      MulAut.congr φ (Subgroup.normalizerConjHom R ⟨x, hx⟩) ∈ ℱ.autP Q := by
  simp [receptiveNormalizer]

/-- `ℱ.receptiveNormalizer φ` is contained in $N_P(R)$. -/
theorem receptiveNormalizer_le_normalizer (ℱ : SubgroupFusion P) {R Q : _root_.Subgroup P}
    (φ : R ≃* Q) : ℱ.receptiveNormalizer φ ≤ _root_.Subgroup.normalizer (R : Set P) :=
  fun x hx ↦ ((ℱ.mem_receptiveNormalizer_iff φ x).mp hx).1

/-- Every subgroup $R \le P$ is contained in `ℱ.receptiveNormalizer φ` for any `φ : R ≃* Q`. -/
theorem le_receptiveNormalizer (ℱ : SubgroupFusion P) {R Q : _root_.Subgroup P} (φ : R ≃* Q) :
    R ≤ ℱ.receptiveNormalizer φ := fun r hr ↦
  (ℱ.mem_receptiveNormalizer_iff φ r).mpr ⟨_root_.Subgroup.le_normalizer hr,
    (ℱ.mem_autP_iff).mpr ⟨(φ ⟨r, hr⟩).1, _root_.Subgroup.le_normalizer (φ ⟨r, hr⟩).2, fun q ↦ by
      change (φ (⟨r, hr⟩ * φ.symm q * ⟨r, hr⟩⁻¹) : P) = _
      rw [map_mul, map_mul, map_inv, φ.apply_symm_apply]; rfl⟩⟩

/-- `Q ≤ P` is `ℱ`-receptive if every `φ ∈ ℱ.Iso R Q` extends to `N_φ →* N_P(Q)`. -/
@[expose] def IsReceptive (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : Prop :=
  ∀ (R : _root_.Subgroup P) (φ : R ≃* Q), φ ∈ ℱ.Iso R Q →
    ∃ ψ : ℱ.receptiveNormalizer φ →* _root_.Subgroup.normalizer (Q : Set P),
      ℱ.Hom (ℱ.receptiveNormalizer φ) (_root_.Subgroup.normalizer (Q : Set P)) ψ ∧
        ∀ r : R, (ψ ⟨r.1, ℱ.le_receptiveNormalizer φ r.2⟩ : P) = (φ r : P)

/-- Definitional unfolding of `ℱ.IsReceptive Q`. -/
theorem isReceptive_def (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.IsReceptive Q ↔ ∀ (R : _root_.Subgroup P) (φ : R ≃* Q), φ ∈ ℱ.Iso R Q →
      ∃ ψ : ℱ.receptiveNormalizer φ →* _root_.Subgroup.normalizer (Q : Set P),
        ℱ.Hom (ℱ.receptiveNormalizer φ) (_root_.Subgroup.normalizer (Q : Set P)) ψ ∧
          ∀ r : R, (ψ ⟨r.1, ℱ.le_receptiveNormalizer φ r.2⟩ : P) = (φ r : P) := Iff.rfl

/-- `Q` is `ℱ`-receptive iff every `φ ∈ ℱ.Iso R Q` extends to an `ℱ`-morphism into `⊤`. -/
theorem isReceptive_iff_exists_hom_top (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.IsReceptive Q ↔ ∀ (R : _root_.Subgroup P) (φ : R ≃* Q), φ ∈ ℱ.Iso R Q →
      ∃ ψ : ℱ.receptiveNormalizer φ →* (⊤ : _root_.Subgroup P),
        ℱ.Hom (ℱ.receptiveNormalizer φ) ⊤ ψ ∧
          ∀ r : R, (ψ ⟨r.1, ℱ.le_receptiveNormalizer φ r.2⟩ : P) = (φ r : P) := by
  refine ⟨fun h R φ hφ ↦ let ⟨ψ, hψ, hext⟩ := h R φ hφ
      ⟨(_root_.Subgroup.inclusion le_top).comp ψ, ℱ.codRestrict_mem le_top hψ, hext⟩,
    fun h R φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ, hext⟩ := h R φ hφ
  have hconj : ∀ (y : ℱ.receptiveNormalizer φ) (u : P), u ∈ Q →
      (ψ y : P) * u * (ψ y : P)⁻¹ ∈ Q := fun y u hu ↦ by
    obtain ⟨r, hr⟩ := φ.surjective ⟨u, hu⟩
    have hr' : (φ r : P) = u := congrArg Subtype.val hr
    have hyr : y.1 * r.1 * y.1⁻¹ ∈ R :=
      (_root_.Subgroup.mem_normalizer_iff.mp (ℱ.receptiveNormalizer_le_normalizer φ y.2) r.1).mp r.2
    have hy' : y * ⟨r.1, ℱ.le_receptiveNormalizer φ r.2⟩ * y⁻¹ =
        ⟨y.1 * r.1 * y.1⁻¹, ℱ.le_receptiveNormalizer φ hyr⟩ := by ext; simp
    have hmul : (ψ y : P) * u * (ψ y : P)⁻¹ =
        (ψ ⟨y.1 * r.1 * y.1⁻¹, ℱ.le_receptiveNormalizer φ hyr⟩ : P) := by
      rw [← hr', ← hext r, ← hy']; simp
    rw [hmul, hext ⟨y.1 * r.1 * y.1⁻¹, hyr⟩]; exact (φ _).2
  have him : ∀ x : ℱ.receptiveNormalizer φ, (ψ x : P) ∈ _root_.Subgroup.normalizer (Q : Set P) :=
    fun x ↦
    _root_.Subgroup.mem_normalizer_iff.mpr fun q ↦ ⟨hconj x q, fun hq ↦ by
      have h1 := hconj x⁻¹ ((ψ x : P) * q * (ψ x : P)⁻¹) hq
      rwa [show (ψ x⁻¹ : P) * ((ψ x : P) * q * (ψ x : P)⁻¹) * (ψ x⁻¹ : P)⁻¹ = q by
        simp [map_inv, mul_assoc]] at h1⟩
  exact ⟨MonoidHom.codRestrict ((⊤ : _root_.Subgroup P).subtype.comp ψ)
    (_root_.Subgroup.normalizer (Q : Set P)) him, ℱ.hom_of_coe_eq hψ (fun _ ↦ rfl), hext⟩

/-- A fusion system `ℱ` over `P` is `p`-saturated if `P` is a finite `p`-group satisfying the
Sylow and extension axioms on all subgroups of `P`. -/
@[expose] def IsSaturated (ℱ : SubgroupFusion P) (p : ℕ) : Prop :=
  Finite P ∧ IsPGroup p P ∧ ∀ Q : _root_.Subgroup P,
    (ℱ.IsFullyNormalized Q → ℱ.IsFullyCentralized Q ∧ ℱ.IsFullyAutomized p Q) ∧
    (ℱ.IsFullyCentralized Q → ℱ.IsReceptive Q)

/-- Definitional unfolding of `ℱ.IsSaturated p`. -/
theorem isSaturated_def (ℱ : SubgroupFusion P) (p : ℕ) :
    ℱ.IsSaturated p ↔ Finite P ∧ IsPGroup p P ∧ ∀ Q : _root_.Subgroup P,
      (ℱ.IsFullyNormalized Q → ℱ.IsFullyCentralized Q ∧ ℱ.IsFullyAutomized p Q) ∧
      (ℱ.IsFullyCentralized Q → ℱ.IsReceptive Q) := Iff.rfl

/-- Every `p`-saturated fusion system has a finite underlying group `P`. -/
theorem IsSaturated.finite {ℱ : SubgroupFusion P} {p : ℕ} (h : ℱ.IsSaturated p) : Finite P := h.1

/-- Every `p`-saturated fusion system is defined over a `p`-group `P`. -/
theorem IsSaturated.isPGroup {ℱ : SubgroupFusion P} {p : ℕ} (h : ℱ.IsSaturated p) :
    IsPGroup p P := h.2.1

end Saturation

/-! ### Isomorphism Invariance of Saturation Predicates -/

section SaturationCongr

variable {P : Type u} {P' : Type v} [Group P] [Group P']
variable {ℱ : SubgroupFusion P} {ℰ : SubgroupFusion P'}

private lemma IsFullyCentralized.of_equiv (e : ℱ.Equiv ℰ) {Q : _root_.Subgroup P}
    (h : ℱ.IsFullyCentralized Q) : ℰ.IsFullyCentralized (Q.map e.toMulEquiv.toMonoidHom) := by
  intro R' hR'; have hRR' := e.map_map_symm R'
  have hc : ∀ A : _root_.Subgroup P, ENat.card (_root_.Subgroup.centralizer
      ((A.map e.toMulEquiv.toMonoidHom : _root_.Subgroup P') : Set P')) =
      ENat.card (_root_.Subgroup.centralizer (A : Set P)) := fun A ↦ by
    rw [← e.map_centralizer A]; exact ENat.card_congr (subgroupMapEquiv e.toMulEquiv _).symm.toEquiv
  rw [← hRR', hc _, hc Q]; exact h _ ((e.isConjugate_iff Q _).mpr (hRR'.symm ▸ hR'))

/-- `IsFullyCentralized` is preserved under fusion-system equivalence. -/
theorem IsFullyCentralized.congr (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    ℱ.IsFullyCentralized Q ↔ ℰ.IsFullyCentralized (Q.map e.toMulEquiv.toMonoidHom) :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ by
    have h' := h.of_equiv e.symm; rwa [Equiv.symm_toMulEquiv, e.map_symm_map Q] at h'⟩

private lemma IsFullyNormalized.of_equiv (e : ℱ.Equiv ℰ) {Q : _root_.Subgroup P}
    (h : ℱ.IsFullyNormalized Q) : ℰ.IsFullyNormalized (Q.map e.toMulEquiv.toMonoidHom) := by
  intro R' hR'; have hRR' := e.map_map_symm R'
  have hn : ∀ A : _root_.Subgroup P, ENat.card (_root_.Subgroup.normalizer
      ((A.map e.toMulEquiv.toMonoidHom : _root_.Subgroup P') : Set P')) =
      ENat.card (_root_.Subgroup.normalizer (A : Set P)) := fun A ↦ by
    rw [← e.map_normalizer A]; exact ENat.card_congr (subgroupMapEquiv e.toMulEquiv _).symm.toEquiv
  rw [← hRR', hn _, hn Q]; exact h _ ((e.isConjugate_iff Q _).mpr (hRR'.symm ▸ hR'))

/-- `IsFullyNormalized` is preserved under fusion-system equivalence. -/
theorem IsFullyNormalized.congr (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    ℱ.IsFullyNormalized Q ↔ ℰ.IsFullyNormalized (Q.map e.toMulEquiv.toMonoidHom) :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ by
    have h' := h.of_equiv e.symm; rwa [Equiv.symm_toMulEquiv, e.map_symm_map Q] at h'⟩

private lemma index_eq_of_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {A : _root_.Subgroup G} {B : _root_.Subgroup H} (h : A.map e.toMonoidHom = B) :
    B.index = A.index := h ▸ _root_.Subgroup.index_map_equiv A e

/-- `IsFullyAutomized` is preserved under fusion-system equivalence. -/
theorem IsFullyAutomized.congr (e : ℱ.Equiv ℰ) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsFullyAutomized p Q ↔ ℰ.IsFullyAutomized p (Q.map e.toMulEquiv.toMonoidHom) := by
  let αEquiv := e.autMulEquiv Q
  have him : ((ℱ.autP Q).subgroupOf (ℱ.Aut Q)).map αEquiv.toMonoidHom =
      (ℰ.autP (Q.map e.toMulEquiv.toMonoidHom)).subgroupOf
        (ℰ.Aut (Q.map e.toMulEquiv.toMonoidHom)) := by
    ext β; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf,
      MulEquiv.coe_toMonoidHom]
    refine ⟨fun ⟨α, hα, hαβ⟩ ↦ ?_, fun hβ ↦ ⟨αEquiv.symm β, ?_, αEquiv.apply_symm_apply β⟩⟩
    · rw [← hαβ, ← Equiv.autP_map ℱ ℰ e Q, _root_.Subgroup.mem_map]
      exact ⟨α.1, hα, (Equiv.autMulEquiv_val e Q α).symm⟩
    · rw [← Equiv.autP_map ℱ ℰ e Q, _root_.Subgroup.mem_map] at hβ; obtain ⟨γ, hγ, hγβ⟩ := hβ
      rwa [((MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).injective
        ((congrArg Subtype.val (αEquiv.apply_symm_apply β)).trans hγβ.symm) :
          (αEquiv.symm β).1 = γ)]
  have hSubEquiv := (subgroupMapEquiv αEquiv ((ℱ.autP Q).subgroupOf (ℱ.Aut Q))).trans
    (MulEquiv.subgroupCongr him)
  simp only [IsFullyAutomized, (index_eq_of_map_mulEquiv αEquiv him).symm]
  exact ⟨fun ⟨hp, hnd⟩ ↦ ⟨hp.of_equiv hSubEquiv, hnd⟩,
    fun ⟨hp, hnd⟩ ↦ ⟨hp.of_equiv hSubEquiv.symm, hnd⟩⟩

private lemma receptiveNormalizer_map_equiv (e : ℱ.Equiv ℰ) {R Q : _root_.Subgroup P} (φ : R ≃* Q) :
    (ℱ.receptiveNormalizer φ).map e.toMulEquiv.toMonoidHom =
      ℰ.receptiveNormalizer (e.mapIso φ) := by
  have hcongr : ∀ (x : P) (hx : x ∈ _root_.Subgroup.normalizer (R : Set P))
      (hx' : e.toMulEquiv x ∈
        _root_.Subgroup.normalizer
          ((R.map e.toMulEquiv.toMonoidHom : _root_.Subgroup P') : Set P')),
      MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)
        (MulAut.congr φ (Subgroup.normalizerConjHom R ⟨x, hx⟩)) =
      MulAut.congr (e.mapIso φ)
        (Subgroup.normalizerConjHom (R.map e.toMulEquiv.toMonoidHom) ⟨e.toMulEquiv x, hx'⟩) := by
    intro x hx hx'; refine MulEquiv.ext fun q' ↦ Subtype.ext ?_
    obtain ⟨q, rfl⟩ := (subgroupMapEquiv e.toMulEquiv Q).surjective q'
    have hL : (((MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)
        (MulAut.congr φ (Subgroup.normalizerConjHom R ⟨x, hx⟩)))
        (subgroupMapEquiv e.toMulEquiv Q q) : Q.map e.toMulEquiv.toMonoidHom) : P') =
        e.toMulEquiv (φ ⟨x * (φ.symm q).1 * x⁻¹,
          (_root_.Subgroup.mem_normalizer_iff.mp hx _).mp (φ.symm q).2⟩).1 := by
      change (subgroupMapEquiv e.toMulEquiv Q ((MulAut.congr φ (Subgroup.normalizerConjHom R
        ⟨x, hx⟩)) ((subgroupMapEquiv e.toMulEquiv Q).symm
        (subgroupMapEquiv e.toMulEquiv Q q))) : P') = _
      rw [MulEquiv.symm_apply_apply]; rfl
    have hsymm : (e.mapIso φ).symm (subgroupMapEquiv e.toMulEquiv Q q) =
        subgroupMapEquiv e.toMulEquiv R (φ.symm q) := by
      change subgroupMapEquiv e.toMulEquiv R (φ.symm ((subgroupMapEquiv e.toMulEquiv Q).symm
        (subgroupMapEquiv e.toMulEquiv Q q))) = _; rw [MulEquiv.symm_apply_apply]
    have hnorm : Subgroup.normalizerConjHom (R.map e.toMulEquiv.toMonoidHom) ⟨e.toMulEquiv x, hx'⟩
        (subgroupMapEquiv e.toMulEquiv R (φ.symm q)) =
        subgroupMapEquiv e.toMulEquiv R ⟨x * (φ.symm q).1 * x⁻¹,
          (_root_.Subgroup.mem_normalizer_iff.mp hx _).mp (φ.symm q).2⟩ := Subtype.ext (by
      simp only [Subgroup.normalizerConjHom_apply, subgroupMapEquiv_coe, map_mul, map_inv])
    have hR : (((MulAut.congr (e.mapIso φ)
        (Subgroup.normalizerConjHom (R.map e.toMulEquiv.toMonoidHom) ⟨e.toMulEquiv x, hx'⟩))
        (subgroupMapEquiv e.toMulEquiv Q q) : Q.map e.toMulEquiv.toMonoidHom) : P') =
        e.toMulEquiv (φ ⟨x * (φ.symm q).1 * x⁻¹,
          (_root_.Subgroup.mem_normalizer_iff.mp hx _).mp (φ.symm q).2⟩).1 := by
      change (e.mapIso φ (Subgroup.normalizerConjHom _ ⟨e.toMulEquiv x, hx'⟩
        ((e.mapIso φ).symm (subgroupMapEquiv e.toMulEquiv Q q))) : P') = _
      rw [hsymm, hnorm, Equiv.mapIso_apply_coe]
    exact hL.trans hR.symm
  ext y; simp only [_root_.Subgroup.mem_map, ℱ.mem_receptiveNormalizer_iff,
    ℰ.mem_receptiveNormalizer_iff]
  constructor
  · rintro ⟨x, ⟨hx, haut⟩, rfl⟩
    have hx' := e.map_normalizer R ▸ _root_.Subgroup.mem_map_of_mem _ hx
    refine ⟨hx', ?_⟩; rw [← Equiv.autP_map ℱ ℰ e Q, _root_.Subgroup.mem_map]
    exact ⟨_, haut, hcongr x hx hx'⟩
  · rintro ⟨hy, haut⟩
    have hy' : e.toMulEquiv.symm y ∈ _root_.Subgroup.normalizer (R : Set P) := by
      obtain ⟨x, hx, hxy⟩ := _root_.Subgroup.mem_map.mp ((e.map_normalizer R).symm ▸ hy)
      simpa [← hxy] using hx
    refine ⟨e.toMulEquiv.symm y, ⟨hy', ?_⟩, e.toMulEquiv.apply_symm_apply y⟩
    rw [← Equiv.autP_map ℱ ℰ e Q, _root_.Subgroup.mem_map] at haut; obtain ⟨α, hα, hαeq⟩ := haut
    have hy'' := (e.toMulEquiv.apply_symm_apply y).symm ▸ hy
    have h1 := hcongr (e.toMulEquiv.symm y) hy' hy''
    rw [show Subgroup.normalizerConjHom (R.map e.toMulEquiv.toMonoidHom)
        ⟨e.toMulEquiv (e.toMulEquiv.symm y), hy''⟩ =
        Subgroup.normalizerConjHom (R.map e.toMulEquiv.toMonoidHom) ⟨y, hy⟩ from
      congrArg _ (Subtype.ext (e.toMulEquiv.apply_symm_apply y))] at h1
    rwa [(MulAut.congr (subgroupMapEquiv e.toMulEquiv Q)).injective (h1.trans hαeq.symm)]

private lemma IsReceptive.of_equiv (e : ℱ.Equiv ℰ) {Q : _root_.Subgroup P} (h : ℱ.IsReceptive Q) :
    ℰ.IsReceptive (Q.map e.toMulEquiv.toMonoidHom) := by
  rw [ℱ.isReceptive_iff_exists_hom_top] at h; rw [ℰ.isReceptive_iff_exists_hom_top]
  intro R' ψ hψ; let R := R'.map e.toMulEquiv.symm.toMonoidHom
  have hRR' : R.map e.toMulEquiv.toMonoidHom = R' := e.map_map_symm R'
  let rIso : R ≃* R' := (subgroupMapEquiv e.toMulEquiv R).trans (MulEquiv.subgroupCongr hRR')
  let φ : R ≃* Q := (rIso.trans ψ).trans (subgroupMapEquiv e.toMulEquiv Q).symm
  have hφcoe : ∀ r : R, e.toMulEquiv (φ r).1 = (ψ ⟨e.toMulEquiv r.1, hRR' ▸
      _root_.Subgroup.mem_map_of_mem e.toMulEquiv.toMonoidHom r.2⟩).1 := fun r ↦ by
    change e.toMulEquiv (((subgroupMapEquiv e.toMulEquiv Q).symm (ψ (rIso r)) : Q) : P) = _
    rw [subgroupMapEquiv_symm_coe, e.toMulEquiv.apply_symm_apply]
    exact congrArg (fun z ↦ (ψ z).1) (Subtype.ext rfl)
  have hφ : φ ∈ ℱ.Iso R Q := by
    rw [e.iso_iff φ]; refine (ℰ.mem_iso_iff).mpr ((ℰ.hom_congr hRR'.symm rfl fun x ↦ ?_).mp hψ)
    rcases x with ⟨xval, hxval⟩; obtain ⟨r, hr, hrx⟩ := _root_.Subgroup.mem_map.mp (hRR' ▸ hxval)
    change (ψ ⟨xval, hxval⟩ : P') =
      (mapHom e.toMulEquiv φ.toMonoidHom ⟨xval, hRR'.symm ▸ hxval⟩ : P')
    rw [show (⟨xval, hRR'.symm ▸ hxval⟩ : R.map e.toMulEquiv.toMonoidHom) =
      subgroupMapEquiv e.toMulEquiv R ⟨r, hr⟩ from Subtype.ext hrx.symm, mapHom_apply]
    exact (congrArg (fun z ↦ (ψ z : P')) (Subtype.ext hrx.symm)).trans (hφcoe ⟨r, hr⟩).symm
  obtain ⟨ext, hextHom, hextVal⟩ := h R φ hφ
  have htop : (⊤ : _root_.Subgroup P).map e.toMulEquiv.toMonoidHom = ⊤ :=
    _root_.Subgroup.map_top_of_surjective _ e.toMulEquiv.surjective
  have hN : (ℱ.receptiveNormalizer φ).map e.toMulEquiv.toMonoidHom = ℰ.receptiveNormalizer ψ := by
    rw [receptiveNormalizer_map_equiv e φ]; ext z; simp only [ℰ.mem_receptiveNormalizer_iff]
    have haut_eq : ∀ (hz1 : z ∈ _root_.Subgroup.normalizer
          ((R.map e.toMulEquiv.toMonoidHom : _root_.Subgroup P') : Set P'))
        (hz2 : z ∈ _root_.Subgroup.normalizer (R' : Set P')),
        MulAut.congr (e.mapIso φ)
            (Subgroup.normalizerConjHom (R.map e.toMulEquiv.toMonoidHom) ⟨z, hz1⟩) =
          MulAut.congr ψ (Subgroup.normalizerConjHom R' ⟨z, hz2⟩) := fun hz1 hz2 ↦ by
      refine MulEquiv.ext fun q' ↦ Subtype.ext ?_
      have hsymm : (((e.mapIso φ).symm q' : R.map e.toMulEquiv.toMonoidHom) : P') =
          (ψ.symm q' : P') := by
        obtain ⟨q, rfl⟩ := (subgroupMapEquiv e.toMulEquiv Q).surjective q'
        have h1 : (e.mapIso φ).symm (subgroupMapEquiv e.toMulEquiv Q q) =
            subgroupMapEquiv e.toMulEquiv R (φ.symm q) := by
          change subgroupMapEquiv e.toMulEquiv R (φ.symm ((subgroupMapEquiv e.toMulEquiv Q).symm
            (subgroupMapEquiv e.toMulEquiv Q q))) = _; rw [MulEquiv.symm_apply_apply]
        rw [h1, subgroupMapEquiv_coe]
        exact e.toMulEquiv.apply_symm_apply (ψ.symm (subgroupMapEquiv e.toMulEquiv Q q)).1
      let w1 := Subgroup.normalizerConjHom (R.map e.toMulEquiv.toMonoidHom) ⟨z, hz1⟩
        ((e.mapIso φ).symm q')
      obtain ⟨r, hr⟩ := (subgroupMapEquiv e.toMulEquiv R).surjective w1
      have hrcoe : e.toMulEquiv r.1 = z * (ψ.symm q').1 * z⁻¹ :=
        (congrArg Subtype.val hr).trans (by
          change z * ((e.mapIso φ).symm q').1 * z⁻¹ = _; rw [hsymm])
      change (e.mapIso φ w1 : P') = (ψ (Subgroup.normalizerConjHom R' ⟨z, hz2⟩ (ψ.symm q')) : P')
      rw [← hr, Equiv.mapIso_apply_coe, hφcoe r]
      exact congrArg (fun u ↦ (ψ u).1) (Subtype.ext hrcoe)
    exact ⟨fun ⟨hz, ha⟩ ↦ ⟨hRR' ▸ hz, haut_eq hz (hRR' ▸ hz) ▸ ha⟩,
      fun ⟨hz, ha⟩ ↦ ⟨hRR'.symm ▸ hz, (haut_eq (hRR'.symm ▸ hz) hz).symm ▸ ha⟩⟩
  let ext' := ((_root_.Subgroup.inclusion htop.le).comp (mapHom e.toMulEquiv ext)).comp
    (_root_.Subgroup.inclusion hN.symm.le)
  refine ⟨ext', ℰ.comp_mem (ℰ.inclusion_mem hN.symm.le)
    (ℰ.comp_mem ((e.map_hom_iff ext).mp hextHom) (ℰ.inclusion_mem htop.le)), fun ⟨rval, hrval⟩ ↦ ?_⟩
  obtain ⟨r, hr, hrr'⟩ := _root_.Subgroup.mem_map.mp (hRR' ▸ hrval)
  have hinc : _root_.Subgroup.inclusion hN.symm.le ⟨rval, ℰ.le_receptiveNormalizer ψ hrval⟩ =
      subgroupMapEquiv e.toMulEquiv (ℱ.receptiveNormalizer φ) ⟨r, ℱ.le_receptiveNormalizer φ hr⟩ :=
    Subtype.ext hrr'.symm
  have hr1 : (ext' ⟨rval, ℰ.le_receptiveNormalizer ψ hrval⟩ : P') =
      e.toMulEquiv (ext ⟨r, ℱ.le_receptiveNormalizer φ hr⟩).1 := by
    simp only [ext', MonoidHom.comp_apply, hinc]
    exact mapHom_apply e.toMulEquiv ext ⟨r, ℱ.le_receptiveNormalizer φ hr⟩
  rw [hr1, hextVal ⟨r, hr⟩, hφcoe ⟨r, hr⟩]; exact congrArg (fun u ↦ (ψ u).1) (Subtype.ext hrr')

/-- `IsReceptive` is preserved under fusion-system equivalence. -/
theorem IsReceptive.congr (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    ℱ.IsReceptive Q ↔ ℰ.IsReceptive (Q.map e.toMulEquiv.toMonoidHom) :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ by
    have h' := h.of_equiv e.symm; rwa [Equiv.symm_toMulEquiv, e.map_symm_map Q] at h'⟩

private lemma IsSaturated.of_equiv (e : ℱ.Equiv ℰ) {p : ℕ} (h : ℱ.IsSaturated p) :
    ℰ.IsSaturated p := by
  rcases h with ⟨_, hp, hsat⟩
  refine ⟨Finite.of_equiv _ e.toMulEquiv.toEquiv, hp.of_equiv e.toMulEquiv, fun Q' ↦ ?_⟩
  let Q := Q'.map e.toMulEquiv.symm.toMonoidHom; rw [← e.map_map_symm Q']
  exact ⟨fun hn ↦ let ⟨hc, ha⟩ := (hsat Q).1 ((IsFullyNormalized.congr e Q).mpr hn)
      ⟨(IsFullyCentralized.congr e Q).mp hc, (IsFullyAutomized.congr e p Q).mp ha⟩,
    fun hc ↦ (IsReceptive.congr e Q).mp ((hsat Q).2 ((IsFullyCentralized.congr e Q).mpr hc))⟩

/-- `IsSaturated` is invariant under fusion-system equivalence. -/
theorem IsSaturated.congr (e : ℱ.Equiv ℰ) (p : ℕ) : ℱ.IsSaturated p ↔ ℰ.IsSaturated p :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end SaturationCongr

/-! ### Puig's Sylow Saturation Theorem (`isSaturated_ofSubgroup_sylow`) -/

section PuigSylow

private lemma card_subgroupOf_eq {G : Type*} [Group G] {H K : _root_.Subgroup G} (h : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (_root_.Subgroup.subgroupOfEquivOfLe h).toEquiv

private lemma relIndex_eq_index_inf_of_normal {N : Type*} [Group N] [Finite N]
    (H C : _root_.Subgroup N) [C.Normal] :
    (H.subgroupOf C).index = (H.subgroupOf (H ⊔ C)).index := by
  have hcard := Nat.card_congr
    (QuotientGroup.quotientInfEquivProdNormalQuotient (H := H) (N := C)).toEquiv
  have hL0 := _root_.Subgroup.card_eq_card_quotient_mul_card_subgroup (C.subgroupOf H)
  have hL1 := _root_.Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf C)
  have hL2 := _root_.Subgroup.card_eq_card_quotient_mul_card_subgroup (C.subgroupOf (H ⊔ C))
  have hCinf : Nat.card (C.subgroupOf H) = Nat.card (↥(H ⊓ C)) := by
    rw [show C.subgroupOf H = (H ⊓ C).subgroupOf H by ext x; simp, card_subgroupOf_eq inf_le_left]
  have hHinf : Nat.card (H.subgroupOf C) = Nat.card (↥(H ⊓ C)) := by
    rw [show H.subgroupOf C = (H ⊓ C).subgroupOf C by ext x; simp, card_subgroupOf_eq inf_le_right]
  have hA : Nat.card (↥H ⧸ C.subgroupOf H) * Nat.card (↥(H ⊓ C)) = Nat.card H := hCinf ▸ hL0.symm
  have hB : Nat.card (↥H ⧸ C.subgroupOf H) * Nat.card C = Nat.card (↥(H ⊔ C)) := by
    rw [hcard, ← card_subgroupOf_eq (H := C) le_sup_right]; exact hL2.symm
  have hsup : (H.subgroupOf (H ⊔ C)).index * Nat.card H = Nat.card (↥(H ⊔ C)) := by
    have := _root_.Subgroup.card_mul_index (H.subgroupOf (H ⊔ C))
    rwa [mul_comm, card_subgroupOf_eq le_sup_left] at this
  have hsub : (H.subgroupOf C).index * Nat.card (↥(H ⊓ C)) = Nat.card C := by
    rw [_root_.Subgroup.index_eq_card, ← hHinf]; exact hL1.symm
  apply mul_right_cancel₀ (mul_pos (Nat.card_pos (α := ↥(H ⊓ C))) (Nat.card_pos (α := H))).ne'
  nlinarith

private lemma sylow_inf_normal_not_dvd_index {N : Type*} [Group N] [Finite N]
    {p : ℕ} [Fact p.Prime] (R : Sylow p N) (C : _root_.Subgroup N) [C.Normal] :
    IsPGroup p ((R : _root_.Subgroup N).subgroupOf C) ∧
      ¬ p ∣ ((R : _root_.Subgroup N).subgroupOf C).index := by
  have heq : ((R : _root_.Subgroup N) ⊓ C).subgroupOf C = (R : _root_.Subgroup N).subgroupOf C := by
    ext x; simp
  refine ⟨heq ▸ (R.isPGroup.to_le inf_le_left).of_equiv
    (_root_.Subgroup.subgroupOfEquivOfLe inf_le_right).symm,
      fun hdvd ↦ R.not_dvd_index (hdvd.trans ?_)⟩
  rw [relIndex_eq_index_inf_of_normal]
  exact _root_.Subgroup.relIndex_dvd_index_of_le (H := (R : _root_.Subgroup N)) (K :=
    (R : _root_.Subgroup N) ⊔ C)
    le_sup_left

private lemma normalizerConj_equivMap_coe {G : Type u} [Group G] (S : _root_.Subgroup G)
    (Q : _root_.Subgroup S)
    (n : _root_.Subgroup.normalizer ((Q.map S.subtype : _root_.Subgroup G) : Set G)) (x : Q) :
    (((MulAut.congr (Q.equivMapOfInjective S.subtype S.subtype_injective)).symm
      (Subgroup.normalizerConjHom (Q.map S.subtype) n) x : S) : G) = n.1 * (x : G) * n.1⁻¹ :=
  congrArg (fun z : Q.map S.subtype ↦ (z : G))
    ((Q.equivMapOfInjective S.subtype S.subtype_injective).apply_symm_apply
      (Subgroup.normalizerConjHom (Q.map S.subtype) n
        (Q.equivMapOfInjective S.subtype S.subtype_injective x)))

private lemma ofSubgroup_normalizerConj_surj {G : Type u} [Group G] (S : _root_.Subgroup G)
    (Q : _root_.Subgroup S) :
    let QG := Q.map S.subtype
    let Φ : _root_.Subgroup.normalizer (QG : Set G) →* MulAut Q :=
      (MulAut.congr (Q.equivMapOfInjective S.subtype S.subtype_injective)).symm.toMonoidHom.comp
        (Subgroup.normalizerConjHom QG)
    Φ.range = (SubgroupFusion.ofSubgroup S).Aut Q ∧
      Φ.ker =
        (_root_.Subgroup.centralizer (QG : Set G)).subgroupOf
          (_root_.Subgroup.normalizer (QG : Set G)) := by
  intro QG Φ; let e := Q.equivMapOfInjective S.subtype S.subtype_injective; constructor
  · ext γ; simp only [MonoidHom.mem_range, SubgroupFusion.mem_aut_iff,
      SubgroupFusion.ofSubgroup_hom_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨g.1, fun x ↦ normalizerConj_equivMap_coe S Q g x⟩, fun ⟨g, hg⟩ ↦ ?_⟩
    have hnorm : g ∈ _root_.Subgroup.normalizer (QG : Set G) := by
      refine _root_.Subgroup.mem_normalizer_iff.mpr fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨q, hq, rfl⟩ := _root_.Subgroup.mem_map.mp hz
        have h := hg ⟨q, hq⟩; change ((γ ⟨q, hq⟩ : S) : G) = g * S.subtype q * g⁻¹ at h
        rw [← h]; exact _root_.Subgroup.mem_map_of_mem _ (γ ⟨q, hq⟩).2
      · obtain ⟨q, hq, hqz⟩ := _root_.Subgroup.mem_map.mp hz; let q' : Q := γ.symm ⟨q, hq⟩
        have h := hg q'; change ((γ (γ.symm ⟨q, hq⟩) : S) : G) = g * q'.1.1 * g⁻¹ at h
        rw [MulEquiv.apply_symm_apply] at h
        exact (mul_left_cancel (mul_right_cancel (h.symm.trans hqz)) : q'.1.1 = z) ▸
          _root_.Subgroup.mem_map_of_mem _ q'.2
    refine ⟨⟨g, hnorm⟩, MulEquiv.ext fun x ↦ Subtype.ext (S.subtype_injective ?_)⟩
    change (((MulAut.congr e).symm (Subgroup.normalizerConjHom (Q.map S.subtype) ⟨g, hnorm⟩)
      x : S) : G) = ((γ x : S) : G)
    rw [normalizerConj_equivMap_coe S Q ⟨g, hnorm⟩ x]; exact (hg x).symm
  · ext n; simp only [Φ, MonoidHom.mem_ker, _root_.Subgroup.mem_subgroupOf,
    _root_.Subgroup.mem_centralizer_iff,
      SetLike.mem_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [(MulAut.congr e).symm.map_eq_one_iff,
      show Subgroup.normalizerConjHom QG n = 1 ↔ n ∈ (Subgroup.normalizerConjHom QG).ker from
        Iff.rfl,
      Subgroup.ker_normalizerConjHom]
    simp [_root_.Subgroup.mem_subgroupOf, _root_.Subgroup.mem_centralizer_iff]

private lemma ofSubgroup_normalizer_map_eq {G : Type u} [Group G] (S : _root_.Subgroup G)
    (Q : _root_.Subgroup S) : (_root_.Subgroup.normalizer (Q : Set S)).map S.subtype =
      _root_.Subgroup.normalizer ((Q.map S.subtype : _root_.Subgroup G) : Set G) ⊓ S := by
  ext g; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_inf,
    _root_.Subgroup.mem_normalizer_iff]; constructor
  · rintro ⟨s, hs, rfl⟩; refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, s.2⟩
    · obtain ⟨q, hq, rfl⟩ :=
      _root_.Subgroup.mem_map.mp hx; exact ⟨s * q * s⁻¹, (hs q).mp hq, by simp⟩
    · obtain ⟨q, hq, hqx⟩ :=
      _root_.Subgroup.mem_map.mp hx; simp only [_root_.Subgroup.coe_subtype] at hqx
      have hxS : x ∈ S := (show x = (s : G)⁻¹ * (q : G) * (s : G) by rw [hqx]; group) ▸
        mul_mem (mul_mem (inv_mem s.2) q.2) s.2
      exact ⟨⟨x, hxS⟩,
        (hs ⟨x, hxS⟩).mpr ((Subtype.ext hqx.symm : s * ⟨x, hxS⟩ * s⁻¹ = q) ▸ hq), rfl⟩
  · rintro ⟨hn, hgS⟩; refine ⟨⟨g, hgS⟩, fun q ↦ ?_, rfl⟩; have h := hn q.1
    exact ⟨fun hq ↦ by
        obtain ⟨r, hr, hreq⟩ :=
          _root_.Subgroup.mem_map.mp (h.mp (_root_.Subgroup.mem_map_of_mem _ hq))
        exact (Subtype.ext hreq.symm : ⟨g, hgS⟩ * q * ⟨g, hgS⟩⁻¹ = r) ▸ hr,
      fun hq ↦ by
        obtain ⟨r, hr, hreq⟩ :=
          _root_.Subgroup.mem_map.mp (h.mpr (_root_.Subgroup.mem_map_of_mem S.subtype hq))
        exact (Subtype.ext hreq.symm : q = r) ▸ hr⟩

private lemma ofSubgroup_centralizer_map_eq {G : Type u} [Group G] (S : _root_.Subgroup G)
    (Q : _root_.Subgroup S) : (_root_.Subgroup.centralizer (Q : Set S)).map S.subtype =
      _root_.Subgroup.centralizer ((Q.map S.subtype : _root_.Subgroup G) : Set G) ⊓ S := by
  ext g
  simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_inf, _root_.Subgroup.mem_centralizer_iff,
    SetLike.mem_coe]
  exact ⟨fun ⟨s, hs, hsg⟩ ↦ ⟨fun _ ⟨q, hq, hqx⟩ ↦ hsg ▸ hqx ▸ congrArg Subtype.val (hs q hq),
      hsg ▸ s.2⟩,
    fun ⟨hc, hgS⟩ ↦ ⟨⟨g, hgS⟩,
      fun q hq ↦ Subtype.ext (hc q.1 (_root_.Subgroup.mem_map_of_mem _ hq)), rfl⟩⟩

private lemma ofSubgroup_normalizer_inter_centralizer {G : Type u} [Group G] (S : _root_.Subgroup G)
    (Q : _root_.Subgroup S) {K : _root_.Subgroup G}
    (hCK : _root_.Subgroup.centralizer ((Q.map S.subtype : _root_.Subgroup G) : Set G) ≤ K) :
    let QG := Q.map S.subtype
    let CG := _root_.Subgroup.centralizer (QG : Set G)
    let NSG := (_root_.Subgroup.normalizer (Q : Set S)).map S.subtype
    let CSG := (_root_.Subgroup.centralizer (Q : Set S)).map S.subtype
    ((NSG.subgroupOf K).subgroupOf (CG.subgroupOf K)).map
        (_root_.Subgroup.subgroupOfEquivOfLe hCK).toMonoidHom = CSG.subgroupOf CG := by
  intro QG CG NSG CSG
  ext ⟨g, hg⟩; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨⟨⟨x, _⟩, _⟩, hxN, hxg⟩; obtain rfl : x = g := congrArg Subtype.val hxg
    change x ∈ NSG at hxN; dsimp [NSG] at hxN; rw [ofSubgroup_normalizer_map_eq] at hxN
    dsimp [CSG]; rw [ofSubgroup_centralizer_map_eq]; exact ⟨hg, hxN.2⟩
  · intro hgC; change g ∈ CSG at hgC; dsimp [CSG] at hgC; rw [ofSubgroup_centralizer_map_eq] at hgC
    refine ⟨⟨⟨g, hCK hg⟩, hg⟩, ?_, rfl⟩
    change g ∈ NSG; dsimp [NSG]; rw [ofSubgroup_normalizer_map_eq]
    exact ⟨_root_.Subgroup.centralizer_le_normalizer _ hg, hgC.2⟩

private lemma ofSubgroup_sylow_normalizer_of_fullyNormalized {G : Type u} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : Sylow p G) (Q : _root_.Subgroup S)
    (hnorm : (SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)).IsFullyNormalized Q) :
    let QG := Q.map S.toSubgroup.subtype
    let N := _root_.Subgroup.normalizer (QG : Set G)
    let NSG := (_root_.Subgroup.normalizer (Q : Set S)).map S.toSubgroup.subtype
    IsPGroup p (NSG.subgroupOf N) ∧ ¬ p ∣ (NSG.subgroupOf N).index := by
  intro QG N NSG
  have hNSG_le_N : NSG ≤ N := by dsimp [NSG]; rw [ofSubgroup_normalizer_map_eq]; exact inf_le_left
  have hNSG_le_S : NSG ≤ S := by dsimp [NSG]; rw [ofSubgroup_normalizer_map_eq]; exact inf_le_right
  obtain ⟨R, hR⟩ := ((S.isPGroup.to_le hNSG_le_S).of_equiv
    (_root_.Subgroup.subgroupOfEquivOfLe hNSG_le_N).symm).exists_le_sylow
  let RG : _root_.Subgroup G := (R : _root_.Subgroup N).map N.subtype
  obtain ⟨T, hT⟩ := (R.isPGroup.map N.subtype).exists_le_sylow
  obtain ⟨g, hgT⟩ := MulAction.exists_smul_eq G T S
  let Q'G : _root_.Subgroup G := MulAut.conj g • QG
  have hNSG_le_RG : NSG ≤ RG := by
    rw [← _root_.Subgroup.map_subgroupOf_eq_of_le hNSG_le_N]; exact _root_.Subgroup.map_mono hR
  have hQ'G_le_S : Q'G ≤ S := by
    have h3 : Q'G ≤ MulAut.conj g • (T : _root_.Subgroup G) :=
      _root_.Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr
        (((_root_.Subgroup.map_mono _root_.Subgroup.le_normalizer).trans hNSG_le_RG).trans hT)
    rwa [← Sylow.coe_subgroup_smul, hgT] at h3
  let Q' : _root_.Subgroup S := Q'G.subgroupOf S.toSubgroup
  have hQ'map : Q'.map S.toSubgroup.subtype = Q'G :=
    _root_.Subgroup.map_subgroupOf_eq_of_le hQ'G_le_S
  have hle_card : Nat.card (_root_.Subgroup.normalizer (Q' : Set S)) ≤
      Nat.card (_root_.Subgroup.normalizer (Q : Set S)) := by
    have h1 := hnorm Q' ((SubgroupFusion.ofSubgroup_isConjugate_iff _).mpr ⟨g, hQ'map⟩)
    rw [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, Nat.cast_le] at h1
    exact h1
  have hRG_le_NQ' : MulAut.conj g • RG ≤
      (_root_.Subgroup.normalizer (Q' : Set S)).map S.toSubgroup.subtype := by
    rw [ofSubgroup_normalizer_map_eq, hQ'map]; refine le_inf ?_ ?_
    · rintro y ⟨r, hr, rfl⟩ z
      have hrN := _root_.Subgroup.mem_normalizer_iff.mp (_root_.Subgroup.map_subtype_le _ hr)
        (g⁻¹ * z * g)
      have hsmul : ∀ w : G, (MulAut.conj g)⁻¹ • w = g⁻¹ * w * g := fun _ ↦ rfl
      change z ∈ MulAut.conj g • QG ↔ (g * r * g⁻¹) * z * (g * r * g⁻¹)⁻¹ ∈ MulAut.conj g • QG
      rw [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hsmul, hsmul,
        show g⁻¹ * (g * r * g⁻¹ * z * (g * r * g⁻¹)⁻¹) * g = r * (g⁻¹ * z * g) * r⁻¹ by group]
      exact hrN
    · have h1 : MulAut.conj g • RG ≤ MulAut.conj g • (T : _root_.Subgroup G) :=
        _root_.Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hT
      rwa [← Sylow.coe_subgroup_smul, hgT] at h1
  have hcard_le : Nat.card RG ≤ Nat.card NSG := by
    have h1 := Nat.card_congr (_root_.Subgroup.equivSMul (MulAut.conj g) RG).toEquiv
    have h2 := _root_.Subgroup.card_le_of_le hRG_le_NQ'
    have h3 := _root_.Subgroup.card_map_of_injective (K := _root_.Subgroup.normalizer (Q' : Set S))
      S.toSubgroup.subtype_injective
    have h4 := _root_.Subgroup.card_map_of_injective (K := _root_.Subgroup.normalizer (Q : Set S))
      S.toSubgroup.subtype_injective
    dsimp only [NSG]; omega
  have hsub_eq : NSG.subgroupOf N = R := _root_.Subgroup.map_injective N.subtype_injective
    (by rw [_root_.Subgroup.map_subgroupOf_eq_of_le hNSG_le_N,
        _root_.Subgroup.eq_of_le_of_card_ge hNSG_le_RG hcard_le])
  rw [hsub_eq]; exact ⟨R.isPGroup, R.not_dvd_index⟩

private lemma ofSubgroup_sylow_centralizer_of_fullyNormalized {G : Type u} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : Sylow p G) (Q : _root_.Subgroup S)
    (hnorm : (SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)).IsFullyNormalized Q) :
    let QG := Q.map S.toSubgroup.subtype
    let CG := _root_.Subgroup.centralizer (QG : Set G)
    let CSG := (_root_.Subgroup.centralizer (Q : Set S)).map S.toSubgroup.subtype
    IsPGroup p (CSG.subgroupOf CG) ∧ ¬ p ∣ (CSG.subgroupOf CG).index ∧
      Nat.card (_root_.Subgroup.centralizer (Q : Set S)) = p ^ (Nat.card CG).factorization p := by
  intro QG CG CSG; let N := _root_.Subgroup.normalizer (QG : Set G)
  obtain ⟨hP, hnd⟩ := ofSubgroup_sylow_normalizer_of_fullyNormalized S Q hnorm
  let R : Sylow p N := hP.toSylow hnd; let C : _root_.Subgroup N := CG.subgroupOf N
  obtain ⟨_, hΦker⟩ := ofSubgroup_normalizerConj_surj (S : _root_.Subgroup G) Q
  have hCNorm : C.Normal := by dsimp [C]; rw [← hΦker]; exact MonoidHom.normal_ker _
  obtain ⟨hCP, hCnd⟩ := sylow_inf_normal_not_dvd_index R C
  let eC : C ≃* CG :=
    _root_.Subgroup.subgroupOfEquivOfLe (_root_.Subgroup.centralizer_le_normalizer _)
  have hCSG_le_CG : CSG ≤ CG := by
    dsimp [CSG]; rw [ofSubgroup_centralizer_map_eq]; exact inf_le_left
  have hmap_eq : ((R : _root_.Subgroup N).subgroupOf C).map eC.toMonoidHom = CSG.subgroupOf CG :=
    ofSubgroup_normalizer_inter_centralizer S.toSubgroup Q
      (_root_.Subgroup.centralizer_le_normalizer _)
  have hP' : IsPGroup p (CSG.subgroupOf CG) :=
    hmap_eq ▸ hCP.of_equiv (subgroupMapEquiv eC ((R : _root_.Subgroup N).subgroupOf C))
  have hnd' : ¬ p ∣ (CSG.subgroupOf CG).index := index_eq_of_map_mulEquiv eC hmap_eq ▸ hCnd
  refine ⟨hP', hnd', ?_⟩
  rw [(_root_.Subgroup.card_map_of_injective S.toSubgroup.subtype_injective).symm,
    ← card_subgroupOf_eq hCSG_le_CG, ← (hP'.toSylow hnd').card_eq_multiplicity]; rfl

private lemma mulEquiv_map_centralizer {G : Type u} [Group G] (e : MulAut G) (Q : _root_.Subgroup G)
    :
    (_root_.Subgroup.centralizer (Q : Set G)).map e.toMonoidHom =
      _root_.Subgroup.centralizer ((Q.map e.toMonoidHom : _root_.Subgroup G) : Set G) := by
  ext y; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, hy⟩ z ⟨q, hq, hqz⟩ ↦ by
      subst hy hqz; simpa [← map_mul] using congrArg e (hx q hq),
    fun hy ↦ ⟨e.symm y, fun q hq ↦ e.injective
      (by simpa [map_mul] using hy (e q) (_root_.Subgroup.mem_map_of_mem e.toMonoidHom hq)),
      e.apply_symm_apply y⟩⟩

private lemma ofSubgroup_centralizer_card_eq {G : Type u} [Group G] (S : _root_.Subgroup G)
    (Q₁ Q₂ : _root_.Subgroup S) (hconj : (SubgroupFusion.ofSubgroup S).IsConjugate Q₁ Q₂) :
    Nat.card (_root_.Subgroup.centralizer ((Q₁.map S.subtype : _root_.Subgroup G) : Set G)) =
      Nat.card (_root_.Subgroup.centralizer ((Q₂.map S.subtype : _root_.Subgroup G) : Set G)) := by
  obtain ⟨g, hg⟩ := (SubgroupFusion.ofSubgroup_isConjugate_iff _).mp hconj
  rw [show (Q₂.map S.subtype : _root_.Subgroup G) =
    (Q₁.map S.subtype).map (MulAut.conj g).toMonoidHom
    from hg, ← mulEquiv_map_centralizer (MulAut.conj g) (Q₁.map S.subtype)]
  exact Nat.card_congr (subgroupMapEquiv (MulAut.conj g) _).toEquiv

private lemma sup_mem_mul_of_normal {G : Type*} [Group G] {H K : _root_.Subgroup G}
    (hH : H ≤ _root_.Subgroup.normalizer (K : Set G)) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
  let M : _root_.Subgroup G :=
    { carrier := { x : G | ∃ h ∈ H, ∃ k ∈ K, x = h * k }
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        exact ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * k₁ * h₂) * k₂, K.mul_mem
          (by simpa using
            (_root_.Subgroup.mem_normalizer_iff.mp (hH (H.inv_mem hh₂)) k₁).mp hk₁) hk₂,
          by group⟩
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        exact ⟨h⁻¹, H.inv_mem hh, h * k⁻¹ * h⁻¹,
          (_root_.Subgroup.mem_normalizer_iff.mp (hH hh) k⁻¹).mp (K.inv_mem hk), by group⟩ }
  exact (sup_le (fun h hh ↦ ⟨h, hh, 1, K.one_mem, by simp⟩)
    (fun k hk ↦ ⟨1, H.one_mem, k, hk, by simp⟩) : H ⊔ K ≤ M) hx

private lemma ofSubgroup_sylow_axiom {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) (Q : _root_.Subgroup S)
    (hnorm : (SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)).IsFullyNormalized Q) :
    (SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)).IsFullyCentralized Q ∧
      (SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)).IsFullyAutomized p Q := by
  classical
  let ℱ := SubgroupFusion.ofSubgroup (S : _root_.Subgroup G); let QG := Q.map S.toSubgroup.subtype
  let N := _root_.Subgroup.normalizer (QG : Set G)
  let NSG := (_root_.Subgroup.normalizer (Q : Set S)).map S.toSubgroup.subtype
  obtain ⟨hP, hnd⟩ := ofSubgroup_sylow_normalizer_of_fullyNormalized S Q hnorm
  let R : Sylow p N := hP.toSylow hnd
  let Φ : N →* MulAut Q :=
    (MulAut.congr (Q.equivMapOfInjective S.toSubgroup.subtype
      S.toSubgroup.subtype_injective)).symm.toMonoidHom.comp (Subgroup.normalizerConjHom QG)
  obtain ⟨hΦrange, _⟩ := ofSubgroup_normalizerConj_surj (S : _root_.Subgroup G) Q
  refine ⟨fun Q' hQ' ↦ ?_, ?_⟩
  · obtain ⟨_, _, hcardQ⟩ := ofSubgroup_sylow_centralizer_of_fullyNormalized S Q hnorm
    have hcard_eq := ofSubgroup_centralizer_card_eq (S : _root_.Subgroup G) Q Q' hQ'
    let CS'G := (_root_.Subgroup.centralizer (Q' : Set S)).map S.toSubgroup.subtype
    let CQ'G := _root_.Subgroup.centralizer
      ((Q'.map S.toSubgroup.subtype : _root_.Subgroup G) : Set G)
    have h1 : CS'G ≤ CQ'G := by dsimp [CS'G]; rw [ofSubgroup_centralizer_map_eq]; exact inf_le_left
    have h2 : CS'G ≤ S := by dsimp [CS'G]; rw [ofSubgroup_centralizer_map_eq]; exact inf_le_right
    obtain ⟨T', hT'⟩ := ((S.isPGroup.to_le h2).of_equiv
      (_root_.Subgroup.subgroupOfEquivOfLe h1).symm).exists_le_sylow
    have hle_sub : Nat.card (_root_.Subgroup.centralizer (Q' : Set S)) ≤
        Nat.card (_root_.Subgroup.centralizer (Q : Set S)) := by
      rw [(_root_.Subgroup.card_map_of_injective S.toSubgroup.subtype_injective).symm,
        ← card_subgroupOf_eq h1]
      exact (_root_.Subgroup.card_le_of_le hT').trans
        (by rw [T'.card_eq_multiplicity, ← hcard_eq, ← hcardQ])
    simpa only [ENat.card_eq_coe_natCard, Nat.cast_le] using hle_sub
  · let RAut := R.mapSurjective Φ.rangeRestrict_surjective
    let eAut : Φ.range ≃* ℱ.Aut Q := MulEquiv.subgroupCongr hΦrange
    have hmap_eq : (RAut : _root_.Subgroup Φ.range).map eAut.toMonoidHom =
        (ℱ.autP Q).subgroupOf (ℱ.Aut Q) := by
      ext ⟨α, hα⟩; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf,
        MulEquiv.coe_toMonoidHom,
        Sylow.coe_mapSurjective, RAut]; constructor
      · rintro ⟨⟨β, _⟩, ⟨n, hnR, hnβ⟩, hβα⟩
        obtain ⟨s, hs, hsn⟩ := _root_.Subgroup.mem_map.mp (hnR : n.1 ∈ NSG)
        refine (ℱ.mem_autP_iff).mpr ⟨s, hs, fun x ↦ S.toSubgroup.subtype_injective ?_⟩
        have hαeq : α = Φ n := by
          have := congrArg Subtype.val hβα; rw [← hnβ] at this; exact this.symm
        rw [hαeq]; exact (normalizerConj_equivMap_coe (S : _root_.Subgroup G) Q n x).trans
          (by have hsn' : s.1 = n.1 := hsn; simp [hsn'])
      · rintro hαautP; obtain ⟨s, hs, hsα⟩ := (ℱ.mem_autP_iff).mp hαautP
        have hsN : s.1 ∈ N := by
          have hmem : s.1 ∈ NSG := _root_.Subgroup.mem_map_of_mem _ hs
          dsimp [NSG] at hmem; rw [ofSubgroup_normalizer_map_eq] at hmem; exact hmem.1
        have hΦs : Φ ⟨s.1, hsN⟩ = α := MulEquiv.ext fun x ↦ Subtype.ext
          (S.toSubgroup.subtype_injective ((normalizerConj_equivMap_coe (S : _root_.Subgroup G) Q
            ⟨s.1, hsN⟩ x).trans (congrArg Subtype.val (hsα x)).symm))
        exact ⟨⟨Φ ⟨s.1, hsN⟩, ⟨⟨s.1, hsN⟩, rfl⟩⟩,
          ⟨⟨s.1, hsN⟩, _root_.Subgroup.mem_map_of_mem _ hs, rfl⟩, Subtype.ext hΦs⟩
    exact ⟨hmap_eq ▸ RAut.isPGroup.map eAut.toMonoidHom,
      index_eq_of_map_mulEquiv eAut hmap_eq ▸ RAut.not_dvd_index⟩

/-- **Puig's Sylow Saturation Theorem**: For every prime `p`, finite group `G`, and Sylow
`p`-subgroup `S : Sylow p G`, the fusion system `ofSubgroup (S : Subgroup G)` is `p`-saturated. -/
theorem isSaturated_ofSubgroup_sylow {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : Sylow p G) : (SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)).IsSaturated p := by
  classical
  let ℱ := SubgroupFusion.ofSubgroup (S : _root_.Subgroup G)
  refine ⟨inferInstance, S.isPGroup, fun Q ↦ ⟨ofSubgroup_sylow_axiom S Q, fun hcent ↦ ?_⟩⟩
  let QG := Q.map S.toSubgroup.subtype; let CG := _root_.Subgroup.centralizer (QG : Set G)
  let CSG := (_root_.Subgroup.centralizer (Q : Set S)).map S.toSubgroup.subtype
  have hCSG_le_CG : CSG ≤ CG := by
    dsimp [CSG]; rw [ofSubgroup_centralizer_map_eq]; exact inf_le_left
  have hCSG_le_S : CSG ≤ S := by dsimp [CSG]; rw [ofSubgroup_centralizer_map_eq]; exact inf_le_right
  have hCSG_p : IsPGroup p (CSG.subgroupOf CG) :=
    (S.isPGroup.to_le hCSG_le_S).of_equiv (_root_.Subgroup.subgroupOfEquivOfLe hCSG_le_CG).symm
  have hCSG_syl : ¬ p ∣ (CSG.subgroupOf CG).index := by
    have : Fintype (_root_.Subgroup S) := Fintype.ofFinite _
    obtain ⟨Qstar, hQstar_mem, hQstar_max⟩ :=
      (Finset.univ.filter (fun R ↦ ℱ.IsConjugate Q R)).exists_max_image
        (fun R ↦ Nat.card (_root_.Subgroup.normalizer (R : Set S)))
        ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℱ.isConjugate_refl Q⟩⟩
    have hQstar_conj : ℱ.IsConjugate Q Qstar := (Finset.mem_filter.mp hQstar_mem).2
    have hQstar_norm : ℱ.IsFullyNormalized Qstar := fun R' hR' ↦ by
      have hmax := hQstar_max R'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℱ.isConjugate_trans hQstar_conj hR'⟩)
      simpa only [ENat.card_eq_coe_natCard, Nat.cast_le] using hmax
    obtain ⟨_, _, hcard_Qstar⟩ :=
      ofSubgroup_sylow_centralizer_of_fullyNormalized S Qstar hQstar_norm
    have hcard_CG := ofSubgroup_centralizer_card_eq (S : _root_.Subgroup G) Q Qstar hQstar_conj
    have hle_cent : Nat.card (_root_.Subgroup.centralizer (Qstar : Set S)) ≤
        Nat.card (_root_.Subgroup.centralizer (Q : Set S)) := by
      have hle_e := hcent Qstar hQstar_conj
      simpa only [ENat.card_eq_coe_natCard, Nat.cast_le] using hle_e
    obtain ⟨T, hT⟩ := hCSG_p.exists_le_sylow
    have h1 : Nat.card (CSG.subgroupOf CG) ≤ p ^ (Nat.card CG).factorization p :=
      T.card_eq_multiplicity ▸ _root_.Subgroup.card_le_of_le hT
    have h3 : Nat.card (_root_.Subgroup.centralizer (Q : Set S)) =
      Nat.card (CSG.subgroupOf CG) := by
      rw [card_subgroupOf_eq hCSG_le_CG]
      exact (_root_.Subgroup.card_map_of_injective S.toSubgroup.subtype_injective).symm
    rw [h3, hcard_Qstar, ← hcard_CG] at hle_cent
    exact (Sylow.ofCard (CSG.subgroupOf CG) (le_antisymm h1 hle_cent)).not_dvd_index
  intro R φ hφ
  obtain ⟨h, hh⟩ :=
    (SubgroupFusion.ofSubgroup_hom_iff (S : _root_.Subgroup G)).mp ((ℱ.mem_iso_iff).mp hφ)
  let Ne := ℱ.receptiveNormalizer φ; let H := MulAut.conj h • Ne.map S.toSubgroup.subtype
  let NSQG := (_root_.Subgroup.normalizer (Q : Set S)).map S.toSubgroup.subtype; let M := NSQG ⊔ CG
  have hNSQG_le_N : NSQG ≤ _root_.Subgroup.normalizer (QG : Set G) := by
    dsimp [NSQG]; rw [ofSubgroup_normalizer_map_eq]; exact inf_le_left
  have hCG_le_N : CG ≤ _root_.Subgroup.normalizer (QG : Set G) :=
    _root_.Subgroup.centralizer_le_normalizer _
  have hM_le_N : M ≤ _root_.Subgroup.normalizer (QG : Set G) := sup_le hNSQG_le_N hCG_le_N
  have hH_le_M : H ≤ M := by
    rintro y ⟨x, hx, rfl⟩; obtain ⟨s, hs, rfl⟩ := _root_.Subgroup.mem_map.mp hx
    obtain ⟨hsN, hsAutP⟩ := (ℱ.mem_receptiveNormalizer_iff φ s).mp hs
    obtain ⟨n, hnQ, hnAut⟩ := (ℱ.mem_autP_iff).mp hsAutP; let c := n.1⁻¹ * (h * s.1 * h⁻¹)
    have hcCG : c ∈ CG := _root_.Subgroup.mem_centralizer_iff.mpr fun q hq ↦ by
      obtain ⟨q0, hq0, rfl⟩ := _root_.Subgroup.mem_map.mp hq; obtain ⟨r0, hr0⟩ :=
        φ.surjective ⟨q0, hq0⟩
      have hq0eq : (q0 : G) = h * (r0 : G) * h⁻¹ := by
        have := hh r0; simp only [MulEquiv.coe_toMonoidHom] at this; rw [← this, hr0]
      have hsr : s * r0.1 * s⁻¹ ∈ R := (_root_.Subgroup.mem_normalizer_iff.mp hsN r0.1).mp r0.2
      have hconj1 : (h * s.1 * h⁻¹) * (h * r0.1.1 * h⁻¹) * (h * s.1 * h⁻¹)⁻¹ =
          n.1 * (h * r0.1.1 * h⁻¹) * n.1⁻¹ := by
        have hA : ((MulAut.congr φ (Subgroup.normalizerConjHom R ⟨s, hsN⟩) (φ r0) : Q) : G) =
            n.1 * ((φ r0 : Q) : G) * n.1⁻¹ := congrArg (fun z : S ↦ (z : G)) (hnAut (φ r0))
        have hC := congrArg (fun z : Q ↦ ((z : S) : G))
          (by simp [MulAut.congr_apply, Subtype.ext_iff] :
            MulAut.congr φ (Subgroup.normalizerConjHom R ⟨s, hsN⟩) (φ r0) =
              φ ⟨s * r0.1 * s⁻¹, hsr⟩)
        have hE : ((φ ⟨s * r0.1 * s⁻¹, hsr⟩ : Q) : G) = h * (s.1 * r0.1.1 * s.1⁻¹) * h⁻¹ := by
          simpa using hh ⟨s * r0.1 * s⁻¹, hsr⟩
        have hD : ((φ r0 : Q) : G) = h * (r0 : G) * h⁻¹ := by simpa using hh r0
        rw [hC, hE, hD] at hA; rw [← hA]; group
      have hconj2 : c * q0.1 * c⁻¹ = q0.1 := by
        rw [hq0eq, show c * (h * r0.1.1 * h⁻¹) * c⁻¹ =
            n.1⁻¹ * ((h * s.1 * h⁻¹) * (h * r0.1.1 * h⁻¹) * (h * s.1 * h⁻¹)⁻¹) * n.1 by
          simp [c, mul_assoc], hconj1]; group
      exact (mul_inv_eq_iff_eq_mul.mp hconj2).symm
    change MulAut.conj h s.1 ∈ M
    rw [show MulAut.conj h s.1 = n.1 * c by simp [c, MulAut.conj_apply]]
    exact M.mul_mem (_root_.Subgroup.mem_sup_left (_root_.Subgroup.mem_map_of_mem _ hnQ))
      (_root_.Subgroup.mem_sup_right hcCG)
  have hNSQG_le_S : NSQG ≤ S := by
    dsimp [NSQG]; rw [ofSubgroup_normalizer_map_eq]; exact inf_le_right
  have hCG_norm_N : (CG.subgroupOf (_root_.Subgroup.normalizer (QG : Set G))).Normal := by
    obtain ⟨_, hΦker⟩ := ofSubgroup_normalizerConj_surj (S : _root_.Subgroup G) Q
    rw [← hΦker]; exact MonoidHom.normal_ker _
  have hNSQG_le_normCG : NSQG ≤ _root_.Subgroup.normalizer (CG : Set G) := fun n hn c ↦
    _root_.Subgroup.mem_normalizer_iff.mp
      ((_root_.Subgroup.normal_subgroupOf_iff_le_normalizer hCG_le_N).mp
        hCG_norm_N (hNSQG_le_N hn)) c
  have hCG_norm_M : (CG.subgroupOf M).Normal :=
    (_root_.Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_right).mpr fun m hm ↦
      (_root_.Subgroup.normal_subgroupOf_iff_le_normalizer hCG_le_N).mp hCG_norm_N (hM_le_N hm)
  have hNSQG_p : IsPGroup p (NSQG.subgroupOf M) :=
    (S.isPGroup.to_le hNSQG_le_S).of_equiv (_root_.Subgroup.subgroupOfEquivOfLe le_sup_left).symm
  have hNSQG_nd : ¬ p ∣ (NSQG.subgroupOf M).index := by
    have hsup_eq : NSQG.subgroupOf M ⊔ CG.subgroupOf M = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
      obtain ⟨n, hn, c, hc, rfl⟩ := sup_mem_mul_of_normal hNSQG_le_normCG hx
      exact (Subtype.ext rfl : (⟨n * c, hx⟩ : M) =
        ⟨n, _root_.Subgroup.mem_sup_left hn⟩ * ⟨c, _root_.Subgroup.mem_sup_right hc⟩) ▸
        _root_.Subgroup.mul_mem _ (_root_.Subgroup.mem_sup_left hn)
          (_root_.Subgroup.mem_sup_right hc)
    have hrel := relIndex_eq_index_inf_of_normal (NSQG.subgroupOf M) (CG.subgroupOf M)
    have htop_idx : ((NSQG.subgroupOf M).subgroupOf (NSQG.subgroupOf M ⊔ CG.subgroupOf M)).index =
        (NSQG.subgroupOf M).index := by
      rw [hsup_eq]; exact (index_eq_of_map_mulEquiv (_root_.Subgroup.topEquiv (G := M))
        (by ext x; simp [_root_.Subgroup.mem_subgroupOf])).symm
    let eC : CG.subgroupOf M ≃* CG := _root_.Subgroup.subgroupOfEquivOfLe le_sup_right
    have hmap : ((NSQG.subgroupOf M).subgroupOf (CG.subgroupOf M)).map eC.toMonoidHom =
        CSG.subgroupOf CG := ofSubgroup_normalizer_inter_centralizer S.toSubgroup Q le_sup_right
    rw [← htop_idx, ← hrel, ← index_eq_of_map_mulEquiv eC hmap]; exact hCSG_syl
  have hH_p : IsPGroup p (H.subgroupOf M) := by
    have heq : H = (Ne.map S.toSubgroup.subtype).map (MulAut.conj h).toMonoidHom := by
      ext x; simp [H, _root_.Subgroup.pointwise_smul_def]
    exact (heq ▸ ((S.isPGroup.to_subgroup Ne).map S.toSubgroup.subtype).map _).of_equiv
      (_root_.Subgroup.subgroupOfEquivOfLe hH_le_M).symm
  obtain ⟨T, hT⟩ := hH_p.exists_le_sylow
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M T (hNSQG_p.toSylow hNSQG_nd)
  obtain ⟨n, hn, c, hc, hm_eq⟩ := sup_mem_mul_of_normal hNSQG_le_normCG m.2
  have hc_conj : ∀ x ∈ Ne, (c * h) * (x : G) * (c * h)⁻¹ ∈ NSQG := fun x hx ↦ by
    have hxH : (⟨h * (x : G) * h⁻¹,
        hH_le_M ⟨(x : G), _root_.Subgroup.mem_map_of_mem _ hx, rfl⟩⟩ : M) ∈ H.subgroupOf M :=
      ⟨(x : G), _root_.Subgroup.mem_map_of_mem _ hx, rfl⟩
    have hxM : MulAut.conj m ⟨h * (x : G) * h⁻¹,
        hH_le_M ⟨(x : G), _root_.Subgroup.mem_map_of_mem _ hx, rfl⟩⟩ ∈
        ((hNSQG_p.toSylow hNSQG_nd : Sylow p M) : _root_.Subgroup M) := by
      rw [← hm, Sylow.coe_subgroup_smul]
      exact _root_.Subgroup.smul_mem_pointwise_smul _ _ _ (hT hxH)
    have hmx : m.1 * (h * (x : G) * h⁻¹) * m.1⁻¹ ∈ NSQG := hxM; rw [hm_eq] at hmx
    rw [show (c * h) * (x : G) * (c * h)⁻¹ =
      n⁻¹ * (n * c * (h * (x : G) * h⁻¹) * (n * c)⁻¹) * n by group]
    exact NSQG.mul_mem (NSQG.mul_mem (NSQG.inv_mem hn) hmx) hn
  have hc_S : ∀ x : Ne, (c * h) * (x : G) * (c * h)⁻¹ ∈ S := fun x ↦ hNSQG_le_S (hc_conj x.1 x.2)
  have hc_N : ∀ x : Ne, (⟨(c * h) * (x : G) * (c * h)⁻¹, hc_S x⟩ : S) ∈
      _root_.Subgroup.normalizer (Q : Set S) := fun x ↦ by
    obtain ⟨y, hy, hyEq⟩ := _root_.Subgroup.mem_map.mp (hc_conj x.1 x.2)
    exact (Subtype.ext hyEq.symm : (⟨(c * h) * (x : G) * (c * h)⁻¹, hc_S x⟩ : S) = y) ▸ hy
  refine ⟨{ toFun := fun x ↦ ⟨⟨(c * h) * (x : G) * (c * h)⁻¹, hc_S x⟩, hc_N x⟩
            map_one' := Subtype.ext (Subtype.ext (by simp))
            map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by
              simp only [_root_.Subgroup.coe_mul]; group)) },
    (SubgroupFusion.ofSubgroup_hom_iff _).mpr ⟨c * h, fun _ ↦ rfl⟩, fun r ↦ ?_⟩
  apply S.toSubgroup.subtype_injective
  have hcomm := (_root_.Subgroup.mem_centralizer_iff.mp hc _
    (_root_.Subgroup.mem_map_of_mem _ (φ r).2)).symm
  simp only [_root_.Subgroup.coe_subtype] at hcomm
  have hhr : ((φ r : S) : G) = h * (r : G) * h⁻¹ := by simpa using hh r
  change (c * h) * (r : G) * (c * h)⁻¹ = (φ r : G)
  rw [show (c * h) * (r : G) * (c * h)⁻¹ = c * (h * (r : G) * h⁻¹) * c⁻¹ by group, ← hhr, hcomm]
  group

end PuigSylow

/-! ### Realizability, Exoticity, Strongly Closed, Centric, and Essential Subgroups -/

section StructuralProperties

variable {P : Type u} [Group P]

/-- A fusion system `ℱ` over `P : Type u` is `p`-realizable if it is isomorphic to `ofSubgroup S`
for a Sylow `p`-subgroup `S` of some finite group `G : Type u`. -/
@[expose] def IsRealizable (ℱ : SubgroupFusion P) (p : ℕ) : Prop :=
  ∃ (G : Type u) (_ : Group G) (_ : Finite G) (S : Sylow p G),
    ℱ.IsIso (ofSubgroup (S : _root_.Subgroup G))

/-- Definitional unfolding of `ℱ.IsRealizable p`. -/
theorem isRealizable_def (ℱ : SubgroupFusion P) (p : ℕ) :
    ℱ.IsRealizable p ↔ ∃ (G : Type u) (_ : Group G) (_ : Finite G) (S : Sylow p G),
      ℱ.IsIso (ofSubgroup (S : _root_.Subgroup G)) := Iff.rfl

private lemma sylow_map_mulEquiv {G : Type v} {G' : Type w} [Group G] [Group G']
    (e : G ≃* G') (p : ℕ) (S : Sylow p G) :
    ∃ S' : Sylow p G', (S' : _root_.Subgroup G') = (S : _root_.Subgroup G).map e.toMonoidHom :=
  ⟨⟨(S : _root_.Subgroup G).map e.toMonoidHom, S.isPGroup.map e.toMonoidHom, fun _ hQ hle y hy ↦ by
    have hQ' := S.maximal_isPGroup.le_of_ge (hQ.map e.symm.toMonoidHom) fun x hx ↦
      _root_.Subgroup.mem_map.mpr ⟨e x, hle (_root_.Subgroup.mem_map_of_mem _ hx), by simp⟩
    exact _root_.Subgroup.mem_map.mpr ⟨e.symm y, hQ' (_root_.Subgroup.mem_map_of_mem _ hy),
      by simp⟩⟩, rfl⟩

private structure SmallCopy (n : ℕ) : Type w where
  val : Fin n

private lemma isRealizable_transfer (ℱ : SubgroupFusion P) (p : ℕ)
    {G₁ : Type v} [Group G₁] [Finite G₁] (S₁ : Sylow p G₁)
    (hIso : ℱ.IsIso (ofSubgroup (S₁ : _root_.Subgroup G₁))) :
    ∃ (G₂ : Type w) (_ : Group G₂) (_ : Finite G₂) (S₂ : Sylow p G₂),
      ℱ.IsIso (ofSubgroup (S₂ : _root_.Subgroup G₂)) := by
  have : Fintype G₁ := Fintype.ofFinite G₁
  let e0 : SmallCopy.{w} (Fintype.card G₁) ≃ G₁ :=
    (⟨SmallCopy.val, SmallCopy.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ :
      SmallCopy.{w} (Fintype.card G₁) ≃ Fin (Fintype.card G₁)).trans (Fintype.equivFin G₁).symm
  let instG : Group (SmallCopy.{w} (Fintype.card G₁)) := e0.group
  have : Finite (SmallCopy.{w} (Fintype.card G₁)) := Finite.of_equiv G₁ e0.symm
  let eG : G₁ ≃* SmallCopy.{w} (Fintype.card G₁) := e0.mulEquiv.symm
  obtain ⟨S₂, hS₂⟩ := sylow_map_mulEquiv eG p S₁
  refine ⟨SmallCopy.{w} (Fintype.card G₁), instG, inferInstance, S₂,
    isIso_trans hIso ⟨(ofSubgroupMapEquiv eG (S₁ : _root_.Subgroup G₁)).trans
      { toMulEquiv := MulEquiv.subgroupCongr hS₂.symm
        map_hom_iff := fun {Q _} φ ↦ by
          simp only [ofSubgroup_hom_iff]; refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, fun y ↦ ?_⟩,
            fun ⟨g, hg⟩ ↦ ⟨g, fun x ↦ ?_⟩⟩
          · obtain ⟨x, rfl⟩ := (subgroupMapEquiv (MulEquiv.subgroupCongr hS₂.symm) Q).surjective y
            rw [mapHom_apply, subgroupMapEquiv_coe]; exact hg x
          · have h1 := hg (subgroupMapEquiv (MulEquiv.subgroupCongr hS₂.symm) Q x)
            rwa [mapHom_apply, subgroupMapEquiv_coe] at h1 }⟩⟩

/-- Universe-polymorphic characterization of `IsRealizable`: existence of a realizing finite group
in *any* universe `v` is equivalent to `IsRealizable`. -/
theorem isRealizable_iff_exists_group (ℱ : SubgroupFusion P) (p : ℕ) :
    ℱ.IsRealizable p ↔ ∃ (G : Type v) (_ : Group G) (_ : Finite G) (S : Sylow p G),
      ℱ.IsIso (ofSubgroup (S : _root_.Subgroup G)) :=
  ⟨fun ⟨_, _, _, S, h⟩ ↦ isRealizable_transfer ℱ p S h,
    fun ⟨_, _, _, S, h⟩ ↦ isRealizable_transfer ℱ p S h⟩

/-- `IsRealizable` is invariant under fusion-system equivalence. -/
theorem IsRealizable.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) : ℱ.IsRealizable p ↔ ℰ.IsRealizable p := by
  rw [ℱ.isRealizable_iff_exists_group.{u, v} p, ℰ.isRealizable_iff_exists_group.{v, v} p]
  exact ⟨fun ⟨G, iG, fG, S, h⟩ ↦ ⟨G, iG, fG, S, isIso_trans ⟨e.symm⟩ h⟩,
    fun ⟨G, iG, fG, S, h⟩ ↦ ⟨G, iG, fG, S, isIso_trans ⟨e⟩ h⟩⟩

/-- Every realizable fusion system is saturated (via Puig's Sylow saturation theorem). -/
theorem IsRealizable.isSaturated {p : ℕ} [Fact p.Prime] {ℱ : SubgroupFusion P}
    (h : ℱ.IsRealizable p) : ℱ.IsSaturated p :=
  let ⟨_, _, _, S, ⟨e⟩⟩ := h; (IsSaturated.congr e p).mpr (isSaturated_ofSubgroup_sylow S)

/-- A fusion system `ℱ` over `P` is `p`-exotic if it is `p`-saturated and not `p`-realizable. -/
@[expose] def IsExotic (ℱ : SubgroupFusion P) (p : ℕ) : Prop :=
  ℱ.IsSaturated p ∧ ¬ ℱ.IsRealizable p

/-- Definitional unfolding of `ℱ.IsExotic p`. -/
theorem isExotic_def (ℱ : SubgroupFusion P) (p : ℕ) :
    ℱ.IsExotic p ↔ ℱ.IsSaturated p ∧ ¬ ℱ.IsRealizable p := Iff.rfl

/-- Characterization of `ℱ.IsExotic p`. -/
@[grind =] theorem isExotic_iff (ℱ : SubgroupFusion P) (p : ℕ) :
    ℱ.IsExotic p ↔ ℱ.IsSaturated p ∧ ¬ ℱ.IsRealizable p := Iff.rfl

/-- `IsExotic` is invariant under fusion-system equivalence. -/
theorem IsExotic.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) : ℱ.IsExotic p ↔ ℰ.IsExotic p := by
  simp only [isExotic_iff, IsSaturated.congr e p, IsRealizable.congr e p]

/-- No realizable fusion system is exotic. -/
theorem IsRealizable.not_isExotic {ℱ : SubgroupFusion P} {p : ℕ} (h : ℱ.IsRealizable p) :
    ¬ ℱ.IsExotic p := fun hex ↦ hex.2 h

/-- A subgroup `N ≤ P` is strongly `ℱ`-closed if every `ℱ`-morphism maps elements of `N` into
`N`. -/
@[expose] def IsStronglyClosed (ℱ : SubgroupFusion P) (N : _root_.Subgroup P) : Prop :=
  ∀ ⦃Q R : _root_.Subgroup P⦄ ⦃φ : Q →* R⦄, ℱ.Hom Q R φ → ∀ x : Q, (x : P) ∈ N → (φ x : P) ∈ N

/-- Definitional unfolding of `ℱ.IsStronglyClosed N`. -/
theorem isStronglyClosed_def (ℱ : SubgroupFusion P) (N : _root_.Subgroup P) :
    ℱ.IsStronglyClosed N ↔
      ∀ ⦃Q R : _root_.Subgroup P⦄ ⦃φ : Q →* R⦄, ℱ.Hom Q R φ → ∀ x : Q, (x : P) ∈ N →
        (φ x : P) ∈ N :=
  Iff.rfl

/-- `N` is strongly `ℱ`-closed iff every `ℱ`-morphism from `Q ≤ N` into `⊤` has image in `N`. -/
theorem isStronglyClosed_iff_map_le (ℱ : SubgroupFusion P) (N : _root_.Subgroup P) :
    ℱ.IsStronglyClosed N ↔ ∀ ⦃Q : _root_.Subgroup P⦄ ⦃φ : Q →* (⊤ : _root_.Subgroup P)⦄,
      Q ≤ N → ℱ.Hom Q ⊤ φ → ((⊤ : _root_.Subgroup P).subtype.comp φ).range ≤ N :=
  ⟨fun h _ _ hQN hφ _ ⟨x, hy⟩ ↦ hy ▸ h hφ x (hQN x.2),
    fun h _ _ _ hφ x hx ↦ h inf_le_right
      (ℱ.restrict_mem inf_le_left (ℱ.codRestrict_mem le_top hφ)) ⟨⟨x.1, ⟨x.2, hx⟩⟩, rfl⟩⟩

/-- The trivial subgroup `⊥` is always strongly `ℱ`-closed. -/
@[simp] theorem isStronglyClosed_bot (ℱ : SubgroupFusion P) : ℱ.IsStronglyClosed ⊥ := by
  intro Q R φ _ x hx; simp only [_root_.Subgroup.mem_bot] at hx ⊢
  rw [show x = 1 from Subtype.ext hx]; simp

/-- The whole group `⊤` is always strongly `ℱ`-closed. -/
@[simp] theorem isStronglyClosed_top (ℱ : SubgroupFusion P) : ℱ.IsStronglyClosed ⊤ :=
  fun _ _ _ _ _ _ ↦ _root_.Subgroup.mem_top _

/-- Every strongly `ℱ`-closed subgroup of `P` is normal in `P`. -/
theorem IsStronglyClosed.normal {ℱ : SubgroupFusion P} {N : _root_.Subgroup P}
    (h : ℱ.IsStronglyClosed N) : N.Normal :=
  ⟨fun n hn g ↦ h (ℱ.conj_mem (Q := N) (R := ⊤) g (fun _ _ ↦ _root_.Subgroup.mem_top _)) ⟨n, hn⟩ hn⟩

/-- Conjugation closure in `ofGroupHom f hf` for strongly closed subgroups. -/
theorem IsStronglyClosed.mem_of_ofGroupHom_conj {G : Type v} [Group G]
    {f : P →* G} {hf : Function.Injective f} {N : _root_.Subgroup P}
    (h : (ofGroupHom f hf).IsStronglyClosed N) {g : G} {x y : P}
    (hx : x ∈ N) (hconj : g * f x * g⁻¹ = f y) : y ∈ N := by
  let Q := _root_.Subgroup.zpowers x
  have hIm : ∀ q : Q, ((MulAut.conj g).toMonoidHom.comp (f.comp Q.subtype)) q ∈ f.range := by
    rintro ⟨q, hq⟩; obtain ⟨k, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hq; refine ⟨y ^ k, ?_⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, _root_.Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, map_zpow, map_zpow, map_zpow, MulAut.conj_apply, hconj]
  let ψ0 : Q →* f.range := ((MulAut.conj g).toMonoidHom.comp (f.comp Q.subtype)).codRestrict _ hIm
  let φ : Q →* (⊤ : _root_.Subgroup P) := (_root_.Subgroup.topEquiv (G := P)).symm.toMonoidHom.comp
    ((MonoidHom.ofInjective hf).symm.toMonoidHom.comp ψ0)
  have hφ : (ofGroupHom f hf).Hom Q ⊤ φ := (ofGroupHom_hom_iff f hf).mpr ⟨g, fun q ↦
    congrArg Subtype.val ((MonoidHom.ofInjective hf).apply_symm_apply (ψ0 q))⟩
  have hy : (φ ⟨x, _root_.Subgroup.mem_zpowers x⟩ : P) = y := hf ((congrArg Subtype.val
    ((MonoidHom.ofInjective hf).apply_symm_apply (ψ0 ⟨x,
      _root_.Subgroup.mem_zpowers x⟩))).trans hconj)
  exact hy ▸ h hφ ⟨x, _root_.Subgroup.mem_zpowers x⟩ hx

/-- `IsStronglyClosed` is preserved under fusion-system equivalence. -/
theorem IsStronglyClosed.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (N : _root_.Subgroup P) :
    ℱ.IsStronglyClosed N ↔ ℰ.IsStronglyClosed (N.map e.toMulEquiv.toMonoidHom) := by
  constructor
  · intro h Q' R' φ' hφ' x' hx'
    have hxN : ((subgroupMapEquiv e.toMulEquiv.symm Q' x' :
        Q'.map e.toMulEquiv.symm.toMonoidHom) : P) ∈ N := by
      rw [subgroupMapEquiv_coe]; obtain ⟨n, hn, hnx⟩ := _root_.Subgroup.mem_map.mp hx'
      simpa [← hnx] using hn
    have hφ'' : ℱ.Hom (Q'.map e.toMulEquiv.symm.toMonoidHom)
        (R'.map e.toMulEquiv.symm.toMonoidHom) (mapHom e.toMulEquiv.symm φ') := by
      simpa only [Equiv.symm_toMulEquiv] using (e.symm.map_hom_iff φ').mp hφ'
    have hres := h hφ'' (subgroupMapEquiv e.toMulEquiv.symm Q' x') hxN
    have heq : e.toMulEquiv ((mapHom e.toMulEquiv.symm φ')
        (subgroupMapEquiv e.toMulEquiv.symm Q' x')).1 = (φ' x').1 := by
      rw [mapHom_apply e.toMulEquiv.symm φ' x', e.toMulEquiv.apply_symm_apply]
    exact heq ▸ _root_.Subgroup.mem_map_of_mem e.toMulEquiv.toMonoidHom hres
  · intro h Q R φ hφ x hx
    have hres := h ((e.map_hom_iff φ).mp hφ) (subgroupMapEquiv e.toMulEquiv Q x)
      (_root_.Subgroup.mem_map_of_mem e.toMulEquiv.toMonoidHom hx)
    rw [mapHom_apply] at hres
    obtain ⟨n, hn, hne⟩ :=
      _root_.Subgroup.mem_map.mp hres; simpa [e.toMulEquiv.injective hne] using hn

/-- A fusion system `ℱ` over `P` is reduction simple if its only strongly `ℱ`-closed subgroups
are `⊥` and `⊤`. -/
@[expose] def IsReductionSimple (ℱ : SubgroupFusion P) : Prop :=
  ∀ N : _root_.Subgroup P, ℱ.IsStronglyClosed N → N = ⊥ ∨ N = ⊤

/-- Definitional unfolding of `ℱ.IsReductionSimple`. -/
theorem isReductionSimple_def (ℱ : SubgroupFusion P) :
    ℱ.IsReductionSimple ↔ ∀ N : _root_.Subgroup P, ℱ.IsStronglyClosed N → N = ⊥ ∨ N = ⊤ := Iff.rfl

/-- Characterization of `ℱ.IsReductionSimple`. -/
@[grind =] theorem isReductionSimple_iff (ℱ : SubgroupFusion P) :
    ℱ.IsReductionSimple ↔ ∀ N : _root_.Subgroup P, ℱ.IsStronglyClosed N → N = ⊥ ∨ N = ⊤ := Iff.rfl

private lemma IsReductionSimple.of_equiv {P₁ P₂ : Type*} [Group P₁] [Group P₂]
    {ℱ : SubgroupFusion P₁} {ℰ : SubgroupFusion P₂} (e : ℱ.Equiv ℰ)
    (h : ℱ.IsReductionSimple) : ℰ.IsReductionSimple := by
  intro N' hN'
  have hNN' := e.map_map_symm N'
  rcases h _ ((IsStronglyClosed.congr e _).mpr (hNN'.symm ▸ hN')) with hbot | htop
  · left; rw [← hNN', hbot]; simp
  · right; rw [← hNN', htop]; exact _root_.Subgroup.map_top_of_surjective _ e.toMulEquiv.surjective

/-- `IsReductionSimple` is invariant under fusion-system equivalence. -/
theorem IsReductionSimple.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) : ℱ.IsReductionSimple ↔ ℰ.IsReductionSimple :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- `Q ≤ P` is `ℱ`-centric if every `ℱ`-conjugate `R` of `Q` satisfies `C_P(R) ≤ R`. -/
@[expose] def IsCentric (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) : Prop :=
  ∀ R : _root_.Subgroup P, ℱ.IsConjugate Q R → _root_.Subgroup.centralizer (R : Set P) ≤ R

/-- Definitional unfolding of `ℱ.IsCentric Q`. -/
theorem isCentric_def (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.IsCentric Q ↔ ∀ R : _root_.Subgroup P, ℱ.IsConjugate Q R →
      _root_.Subgroup.centralizer (R : Set P) ≤ R :=
  Iff.rfl

/-- Characterization of `ℱ.IsCentric Q`. -/
@[grind =] theorem isCentric_iff (ℱ : SubgroupFusion P) (Q : _root_.Subgroup P) :
    ℱ.IsCentric Q ↔ ∀ R : _root_.Subgroup P, ℱ.IsConjugate Q R →
      _root_.Subgroup.centralizer (R : Set P) ≤ R :=
  Iff.rfl

/-- When `P` is finite, the top subgroup `⊤` is `ℱ`-centric. -/
theorem isCentric_top [Finite P] (ℱ : SubgroupFusion P) : ℱ.IsCentric ⊤ := by
  rintro R ⟨e, _⟩ x _
  rw [_root_.Subgroup.eq_top_of_card_eq R ((Nat.card_congr e.symm.toEquiv).trans
    (Nat.card_congr (_root_.Subgroup.topEquiv (G := P)).toEquiv))]
  trivial

/-- `IsCentric` is invariant under `ℱ`-conjugacy. -/
theorem IsCentric.of_isConjugate {ℱ : SubgroupFusion P} {Q R : _root_.Subgroup P}
    (hQ : ℱ.IsCentric Q) (hQR : ℱ.IsConjugate Q R) : ℱ.IsCentric R :=
  fun T hRT ↦ hQ T (ℱ.isConjugate_trans hQR hRT)

/-- `IsCentric` is preserved under fusion-system equivalence. -/
theorem IsCentric.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (Q : _root_.Subgroup P) :
    ℱ.IsCentric Q ↔ ℰ.IsCentric (Q.map e.toMulEquiv.toMonoidHom) := by
  constructor
  · intro h R' hR'
    have hRR' := e.map_map_symm R'
    rw [← hRR', ← e.map_centralizer _]
    exact _root_.Subgroup.map_mono (h _ ((e.isConjugate_iff Q _).mpr (hRR'.symm ▸ hR')))
  · intro h R hR x hx
    have h1 := h (R.map e.toMulEquiv.toMonoidHom) ((e.isConjugate_iff Q R).mp hR)
    rw [← e.map_centralizer R] at h1
    obtain ⟨r, hr, hrx⟩ := _root_.Subgroup.mem_map.mp (h1 (_root_.Subgroup.mem_map_of_mem _ hx))
    exact e.toMulEquiv.injective hrx ▸ hr

end StructuralProperties

end SubgroupFusion

section StronglyPEmbedded

/-- A group `H` has a strongly `p`-embedded subgroup if there exists a proper finite subgroup
`M < ⊤` with `p ∣ |M|` such that `M ⊓ (MulAut.conj g • M)` is finite of order prime to `p`
for every `g ∉ M`. -/
@[expose] def HasStronglyPEmbeddedSubgroup (p : ℕ) (H : Type*) [Group H] : Prop :=
  ∃ M : _root_.Subgroup H, M < ⊤ ∧ Finite M ∧ p ∣ Nat.card M ∧
    ∀ g : H, g ∉ M → Finite ↥(M ⊓ (MulAut.conj g • M)) ∧
      ¬ p ∣ Nat.card ↥(M ⊓ (MulAut.conj g • M))

/-- Definitional unfolding of `HasStronglyPEmbeddedSubgroup p H`. -/
theorem hasStronglyPEmbeddedSubgroup_def (p : ℕ) (H : Type*) [Group H] :
    HasStronglyPEmbeddedSubgroup p H ↔ ∃ M : _root_.Subgroup H, M < ⊤ ∧ Finite M ∧ p ∣ Nat.card M ∧
      ∀ g : H, g ∉ M → Finite ↥(M ⊓ (MulAut.conj g • M)) ∧
        ¬ p ∣ Nat.card ↥(M ⊓ (MulAut.conj g • M)) := Iff.rfl

/-- Characterization of `HasStronglyPEmbeddedSubgroup p H` when `H` is finite. -/
theorem hasStronglyPEmbeddedSubgroup_iff_of_finite (p : ℕ) (H : Type*) [Group H]
    [Finite H] : HasStronglyPEmbeddedSubgroup p H ↔
      ∃ M : _root_.Subgroup H, M < ⊤ ∧ p ∣ Nat.card M ∧
      ∀ g : H, g ∉ M → ¬ p ∣ Nat.card ↥(M ⊓ (MulAut.conj g • M)) :=
  ⟨fun ⟨M, hlt, _, hdvd, h⟩ ↦ ⟨M, hlt, hdvd, fun g hg ↦ (h g hg).2⟩,
    fun ⟨M, hlt, hdvd, h⟩ ↦ ⟨M, hlt, inferInstance, hdvd, fun g hg ↦ ⟨inferInstance, h g hg⟩⟩⟩

private lemma hasStronglyPEmbeddedSubgroup_map {A B : Type*} [Group A] [Group B]
    (f : A ≃* B) (p : ℕ) (hA : HasStronglyPEmbeddedSubgroup p A) :
    HasStronglyPEmbeddedSubgroup p B := by
  obtain ⟨M, hlt, hfin, hdvd, h⟩ := hA
  refine ⟨M.map f.toMonoidHom,
    lt_of_le_of_ne le_top fun htop ↦ hlt.ne (eq_top_iff.mpr fun a _ ↦ ?_),
    Finite.of_equiv M (SubgroupFusion.subgroupMapEquiv f M).toEquiv,
    by rwa [Nat.card_congr (SubgroupFusion.subgroupMapEquiv f M).symm.toEquiv], fun b hb ↦ ?_⟩
  · obtain ⟨m, hmM, hma⟩ := _root_.Subgroup.mem_map.mp (htop ▸ _root_.Subgroup.mem_top (f a))
    exact f.injective hma ▸ hmM
  · have ha : f.symm b ∉ M := fun hm ↦
      hb (_root_.Subgroup.mem_map.mpr ⟨f.symm b, hm, f.apply_symm_apply b⟩)
    have hsmulA : ∀ u x : A, (MulAut.conj u)⁻¹ • x = u⁻¹ * x * u := fun _ _ ↦ rfl
    have hsmulB : ∀ u x : B, (MulAut.conj u)⁻¹ • x = u⁻¹ * x * u := fun _ _ ↦ rfl
    have heq : (M ⊓ (MulAut.conj (f.symm b) • M)).map f.toMonoidHom =
        M.map f.toMonoidHom ⊓ (MulAut.conj b • M.map f.toMonoidHom) := by
      ext y; simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_inf,
        _root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hsmulA, hsmulB]
      exact ⟨fun ⟨a, ⟨haM, hconj⟩, hy⟩ ↦ hy ▸ ⟨⟨a, haM, rfl⟩,
          ⟨(f.symm b)⁻¹ * a * f.symm b, hconj, by simp [map_mul, map_inv]⟩⟩,
        fun ⟨⟨a, haM, hy⟩, ⟨m, hmM, hmeq⟩⟩ ↦ hy ▸ ⟨a, ⟨haM,
          (f.injective (by simpa [map_mul, map_inv] using (hy ▸ hmeq).symm) :
            (f.symm b)⁻¹ * a * f.symm b = m).symm ▸ hmM⟩, rfl⟩⟩
    obtain ⟨hfin', hnd'⟩ := h (f.symm b) ha
    exact ⟨heq ▸ Finite.of_equiv _ (SubgroupFusion.subgroupMapEquiv f _).toEquiv,
      (heq ▸ Nat.card_congr (SubgroupFusion.subgroupMapEquiv f _).symm.toEquiv) ▸ hnd'⟩

/-- `HasStronglyPEmbeddedSubgroup` is invariant under group isomorphism. -/
theorem HasStronglyPEmbeddedSubgroup.congr {H H' : Type*} [Group H] [Group H']
    (e : H ≃* H') (p : ℕ) :
    HasStronglyPEmbeddedSubgroup p H ↔ HasStronglyPEmbeddedSubgroup p H' :=
  ⟨hasStronglyPEmbeddedSubgroup_map e p, hasStronglyPEmbeddedSubgroup_map e.symm p⟩

end StronglyPEmbedded

namespace SubgroupFusion

section Essential

variable {P : Type u} [Group P]

/-- `Q ≤ P` is `ℱ`-essential (at `p`) if `Q < ⊤`, `Q` is `ℱ`-centric and fully `ℱ`-normalized,
and `ℱ.Out Q` has a strongly `p`-embedded subgroup. -/
@[expose] def IsEssential (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) : Prop :=
  Q < ⊤ ∧ ℱ.IsCentric Q ∧ ℱ.IsFullyNormalized Q ∧ HasStronglyPEmbeddedSubgroup p (ℱ.Out Q)

/-- Definitional unfolding of `ℱ.IsEssential p Q`. -/
theorem isEssential_def (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsEssential p Q ↔ Q < ⊤ ∧ ℱ.IsCentric Q ∧ ℱ.IsFullyNormalized Q ∧
      HasStronglyPEmbeddedSubgroup p (ℱ.Out Q) := Iff.rfl

/-- Characterization of `ℱ.IsEssential p Q`. -/
@[grind =] theorem isEssential_iff (ℱ : SubgroupFusion P) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsEssential p Q ↔ Q < ⊤ ∧ ℱ.IsCentric Q ∧ ℱ.IsFullyNormalized Q ∧
      HasStronglyPEmbeddedSubgroup p (ℱ.Out Q) := Iff.rfl

/-- `IsEssential` is preserved under fusion-system equivalence. -/
theorem IsEssential.congr {P' : Type v} [Group P'] {ℱ : SubgroupFusion P}
    {ℰ : SubgroupFusion P'} (e : ℱ.Equiv ℰ) (p : ℕ) (Q : _root_.Subgroup P) :
    ℱ.IsEssential p Q ↔ ℰ.IsEssential p (Q.map e.toMulEquiv.toMonoidHom) := by
  have hlt : Q < ⊤ ↔ Q.map e.toMulEquiv.toMonoidHom < ⊤ := by
    rw [lt_top_iff_ne_top, lt_top_iff_ne_top, not_iff_not]
    exact ⟨by rintro rfl; exact _root_.Subgroup.map_top_of_surjective _ e.toMulEquiv.surjective,
      fun htop ↦ by rw [← e.map_symm_map Q, htop]; exact
        _root_.Subgroup.map_top_of_surjective _ e.toMulEquiv.symm.surjective⟩
  simp only [isEssential_iff, hlt, IsCentric.congr e Q, IsFullyNormalized.congr e Q,
    HasStronglyPEmbeddedSubgroup.congr (e.outMulEquiv Q) p]

end Essential

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

private lemma isPGroup_zmod (p : ℕ) [Fact p.Prime] : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1)
    (by rw [pow_one, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])

/-- Positive `[Nontrivial]` witness for `IsSaturated`: `ofSubgroup ⊤` on
`Multiplicative (ZMod p)` is `p`-saturated. -/
theorem isSaturated_ofSubgroup_top_zmod (p : ℕ) [Fact p.Prime] :
    (SubgroupFusion.ofSubgroup (⊤ : _root_.Subgroup (Multiplicative (ZMod p)))).IsSaturated p :=
  SubgroupFusion.isSaturated_ofSubgroup_sylow (((isPGroup_zmod p).to_subgroup ⊤).toSylow
    (by rw [_root_.Subgroup.index_top]; exact Nat.Prime.not_dvd_one Fact.out))

/-- Positive `[Nontrivial]` witness for `IsRealizable` on `Multiplicative (ZMod p)`. -/
theorem isRealizable_ofSubgroup_top_zmod (p : ℕ) [Fact p.Prime] :
    (SubgroupFusion.ofSubgroup (⊤ : _root_.Subgroup (Multiplicative (ZMod p)))).IsRealizable p :=
  ⟨Multiplicative (ZMod p), inferInstance, inferInstance,
    ((isPGroup_zmod p).to_subgroup ⊤).toSylow
      (by rw [_root_.Subgroup.index_top]; exact Nat.Prime.not_dvd_one Fact.out),
    SubgroupFusion.isIso_refl _⟩

/-- Negative `[Nontrivial]` witness for `IsExotic` on `Multiplicative (ZMod p)`. -/
theorem not_isExotic_ofSubgroup_top_zmod (p : ℕ) [Fact p.Prime] :
    ¬ (SubgroupFusion.ofSubgroup (⊤ : _root_.Subgroup (Multiplicative (ZMod p)))).IsExotic p :=
  (isRealizable_ofSubgroup_top_zmod p).not_isExotic

/-- Positive `[Nontrivial]` witness for `IsReductionSimple` on `Multiplicative (ZMod p)`. -/
theorem isReductionSimple_ofSubgroup_top_zmod (p : ℕ) [Fact p.Prime] :
    (SubgroupFusion.ofSubgroup
      (⊤ : _root_.Subgroup (Multiplicative (ZMod p)))).IsReductionSimple := by
  intro N _
  have hcard : Nat.card (↥(⊤ : _root_.Subgroup (Multiplicative (ZMod p)))) = p := by
    rw [Nat.card_congr (_root_.Subgroup.topEquiv (G := Multiplicative (ZMod p))).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hdvd : Nat.card N ∣ p := by
    have h0 := _root_.Subgroup.card_subgroup_dvd_card N; rwa [hcard] at h0
  exact ((Nat.dvd_prime Fact.out).mp hdvd).imp
    _root_.Subgroup.card_eq_one.mp fun hp ↦ _root_.Subgroup.eq_top_of_card_eq N (hcard.symm ▸ hp)

/-- Negative `[Nontrivial]` witness for `IsReductionSimple` on $C_p \times C_p$. -/
theorem not_isReductionSimple_ofSubgroup_top_zmod_prod (p : ℕ) [Fact p.Prime] :
    ¬ (SubgroupFusion.ofSubgroup
        (⊤ : _root_.Subgroup
          (Multiplicative (ZMod p) × Multiplicative (ZMod p)))).IsReductionSimple := by
  intro hsim
  let P := ↥(⊤ : _root_.Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod p)))
  let N : _root_.Subgroup P := (_root_.Subgroup.topEquiv.symm.toMonoidHom.comp
    (MonoidHom.inl (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))).range
  have hsc : (SubgroupFusion.ofSubgroup
      (⊤ : _root_.Subgroup
        (Multiplicative (ZMod p) × Multiplicative (ZMod p)))).IsStronglyClosed N := by
    intro Q R φ hφ ⟨x, hxQ⟩ hxN; obtain ⟨g, hg⟩ := (SubgroupFusion.ofSubgroup_hom_iff _).mp hφ
    convert hxN using 1; exact Subtype.ext ((hg ⟨x, hxQ⟩).trans (mul_inv_cancel_comm _ _))
  rcases hsim N hsc with hbot | htop
  · have h1 : (⟨(Multiplicative.ofAdd (1 : ZMod p), 1), trivial⟩ : P) ∈ N :=
      ⟨Multiplicative.ofAdd (1 : ZMod p), rfl⟩
    rw [hbot, _root_.Subgroup.mem_bot] at h1
    exact one_ne_zero (congrArg (fun z : P ↦ Multiplicative.toAdd z.1.1) h1)
  · obtain ⟨x, hx⟩ : (⟨(1, Multiplicative.ofAdd (1 : ZMod p)), trivial⟩ : P) ∈ N :=
      htop ▸ _root_.Subgroup.mem_top _
    exact one_ne_zero (congrArg (fun z : P ↦ Multiplicative.toAdd z.1.2) hx).symm

/-- Negative `[Nontrivial]` witness for `IsSaturated`: the universal fusion system on
$C_2 \times C_2$ is not $2$-saturated. -/
theorem not_isSaturated_universal_zmod_two_prod :
    ¬ (SubgroupFusion.universal (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).IsSaturated
      2 := by
  rintro ⟨_, _, hsat⟩
  let P := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let ℱ := SubgroupFusion.universal P
  have hnorm : ℱ.IsFullyNormalized (⊤ : _root_.Subgroup P) := fun R _ ↦ by
    rw [_root_.Subgroup.normalizer_eq_top (H := (⊤ : _root_.Subgroup P))]
    exact (ENat.card_le_card_of_injective Subtype.val_injective).trans_eq
      (ENat.card_congr (_root_.Subgroup.topEquiv (G := P)).toEquiv).symm
  obtain ⟨_, hauto⟩ := (hsat ⊤).1 hnorm
  let swapAut : MulAut (⊤ : _root_.Subgroup P) :=
    { toFun := fun ⟨⟨x, y⟩, _⟩ ↦ ⟨⟨y, x⟩, trivial⟩
      invFun := fun ⟨⟨x, y⟩, _⟩ ↦ ⟨⟨y, x⟩, trivial⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_mul' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hswap_mem : swapAut ∈ ℱ.Aut ⊤ :=
    (SubgroupFusion.mem_aut_iff ℱ).mpr ((SubgroupFusion.universal_hom_iff).mpr swapAut.injective)
  have hswap_ne : swapAut ≠ 1 := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by
    simpa [swapAut] using (congrArg (fun α : MulAut (⊤ : _root_.Subgroup P) ↦
      (α ⟨(Multiplicative.ofAdd 1, 1), trivial⟩).1.1) h).symm)
  have hautP_bot : ℱ.autP ⊤ = ⊥ := eq_bot_iff.mpr fun α hα ↦ by
    obtain ⟨n, _, hn⟩ := (ℱ.mem_autP_iff).mp hα
    exact MulEquiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by simpa [mul_comm] using hn ⟨x, hx⟩)
  have hord : orderOf (⟨swapAut, hswap_mem⟩ : ℱ.Aut ⊤) = 2 :=
    orderOf_eq_prime (Subtype.ext (MulEquiv.ext fun ⟨⟨_, _⟩, _⟩ ↦ rfl))
      (fun h ↦ hswap_ne (congrArg Subtype.val h))
  refine hauto.2 ?_
  rw [show (ℱ.autP ⊤).subgroupOf (ℱ.Aut ⊤) = ⊥ by rw [hautP_bot]; simp, _root_.Subgroup.index_bot]
  have hdvd := orderOf_dvd_natCard (⟨swapAut, hswap_mem⟩ : ℱ.Aut ⊤)
  rwa [hord] at hdvd

/-- Negative `[Nontrivial]` witness for `IsCentric`: `⊥` is not centric in a nontrivial cyclic
`p`-group. -/
theorem not_isCentric_bot_zmod (p : ℕ) [Fact p.Prime] :
    ¬ (SubgroupFusion.ofSubgroup (⊤ : _root_.Subgroup (Multiplicative (ZMod p)))).IsCentric ⊥ := by
  intro h
  have h1 : (⟨Multiplicative.ofAdd (1 : ZMod p), trivial⟩ :
      ↥(⊤ : _root_.Subgroup (Multiplicative (ZMod p)))) ∈ (⊥ : _root_.Subgroup _) :=
    h ⊥ (SubgroupFusion.isConjugate_refl _ ⊥) (by simp [_root_.Subgroup.mem_centralizer_iff])
  rw [_root_.Subgroup.mem_bot] at h1
  exact one_ne_zero (congrArg (fun z : ↥(⊤ : _root_.Subgroup (Multiplicative (ZMod p))) ↦
    Multiplicative.toAdd z.1) h1)

private lemma mem_zpowers_sr0_iff {x : DihedralGroup 3} :
    x ∈ _root_.Subgroup.zpowers (DihedralGroup.sr 0) ↔ x = 1 ∨ x = DihedralGroup.sr 0 := by
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [_root_.Subgroup.one_mem _,
    _root_.Subgroup.mem_zpowers _]⟩
  obtain ⟨k, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hx
  have hsq : (DihedralGroup.sr (0 : ZMod 3)) ^ 2 = 1 := by decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [← two_mul, zpow_mul, zpow_ofNat, hsq, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul, zpow_one]

/-- Positive `[Nontrivial]` witness for `HasStronglyPEmbeddedSubgroup`: `DihedralGroup 3` has a
strongly $2$-embedded subgroup of order $2$. -/
private theorem hasStronglyPEmbeddedSubgroup_two_dihedral_three :
    HasStronglyPEmbeddedSubgroup 2 (DihedralGroup 3) := by
  let M : _root_.Subgroup (DihedralGroup 3) := _root_.Subgroup.zpowers (DihedralGroup.sr 0)
  have hMcard : Nat.card M = 2 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hMlt : M < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have h1 : Nat.card (DihedralGroup 3) = 2 := by
      rw [← hMcard, ← Nat.card_congr (_root_.Subgroup.topEquiv (G :=
        DihedralGroup 3)).toEquiv, htop]
    have h2 : Nat.card (DihedralGroup 3) = 6 := by rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    omega
  refine ⟨M, hMlt, inferInstance, by rw [hMcard], fun g hg ↦ ⟨inferInstance, ?_⟩⟩
  have hinf : M ⊓ (MulAut.conj g • M) = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
    rcases mem_zpowers_sr0_iff.mp hx1 with rfl | rfl
    · rfl
    · exfalso; apply hg
      rcases mem_zpowers_sr0_iff.mp (_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx2)
        with h1 | h1
      · change g⁻¹ * DihedralGroup.sr 0 * g = 1 at h1
        cases (show DihedralGroup.sr (0 : ZMod 3) = 1 by
          calc DihedralGroup.sr 0 = g * (g⁻¹ * DihedralGroup.sr 0 * g) * g⁻¹ := by group
            _ = g * 1 * g⁻¹ := by rw [h1]
            _ = 1 := by group)
      · rcases g with i | i <;> fin_cases i <;>
          first
          | exact M.one_mem
          | exact _root_.Subgroup.mem_zpowers _
          | (exfalso; revert h1; decide)
  rw [hinf, _root_.Subgroup.card_bot]; exact Nat.Prime.not_dvd_one Nat.prime_two

/-- Negative `[Nontrivial]` witness for `HasStronglyPEmbeddedSubgroup` on
`Multiplicative (ZMod p)`. -/
theorem not_hasStronglyPEmbeddedSubgroup_zmod (p : ℕ) [Fact p.Prime] :
    ¬ HasStronglyPEmbeddedSubgroup p (Multiplicative (ZMod p)) := by
  rintro ⟨M, hlt, _, hdvd, _⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hdvdM : Nat.card M ∣ p := by
    have h0 := _root_.Subgroup.card_subgroup_dvd_card M; rwa [hcard] at h0
  rcases (Nat.dvd_prime Fact.out).mp hdvdM with h1 | hp
  · rw [h1] at hdvd; exact Nat.Prime.not_dvd_one Fact.out hdvd
  · exact hlt.ne (_root_.Subgroup.eq_top_of_card_eq M (hcard.symm ▸ hp))

end Witnesses

end SubgroupFusion

end PaperLib
