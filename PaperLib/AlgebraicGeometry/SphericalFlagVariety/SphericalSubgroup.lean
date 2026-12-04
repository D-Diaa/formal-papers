module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.GroupTheory.Coset.DoubleCoset.Commensurable
public import PaperLib.GroupTheory.Coset.DoubleCoset.Involution
public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

import PaperLib.GroupTheory.Coset.DoubleCoset.Quotient
import PaperLib.GroupTheory.Coxeter.TitsSystem.SplitBNPair
import PaperLib.RepresentationTheory.LinearGroup.ParabolicSemistability

/-!
# Orbit-Coset Reciprocity, Fibered Sphericity, and Spherical Subgroups of Tits Systems

This module develops: orbit-coset reciprocity, fibered
subgroup orbit decompositions over $G$-orbits, five-way characterizations and permanence of
spherical subgroups of Tits systems, and the torus sphericity dichotomy between $\mathrm{GL}_2(k)$
($3$ orbits whenever $|k^\times| \ge 2$) and $\mathrm{GL}_3(k)$ (infinitely many orbits over
infinite fields).

## Main declarations

- `TauCeti.TitsSystem.IsSpherical`, `TauCeti.TitsSystem.isSpherical_def`,
  `TauCeti.TitsSystem.isSpherical_iff`
- `Subgroup.leftCosetOrbitSwapEquiv`, `Subgroup.leftCosetOrbitEquivProdOrbit`,
  `Subgroup.leftCosetOrbitMapOfLE`, `Subgroup.leftCosetOrbitMapOfLE_surjective`
- `MulAction.orbitQuotientSubgroupEquivSigma`, `MulAction.orbitSubgroupEquivLeftCosetOrbit`,
  `MulAction.orbitSubgroupEquivDoubleCoset`, `MulAction.finite_orbitQuotient_subgroup_iff`
- `TauCeti.TitsSystem.isSpherical_tfae`, `TauCeti.TitsSystem.isSpherical_iff_finite_orbit_borel`,
  `TauCeti.TitsSystem.isSpherical_iff_finite_doubleCoset`,
  `TauCeti.TitsSystem.isSpherical_iff_finite_orbit_prod`,
  `TauCeti.TitsSystem.isSpherical_iff_forall_standardParabolic`,
  `TauCeti.TitsSystem.IsSpherical.mono`, `TauCeti.TitsSystem.IsSpherical.of_le_of_finite_quotient`,
  `TauCeti.TitsSystem.isSpherical_map_conj_iff`,
  `TauCeti.TitsSystem.finite_orbitQuotient_map_conj_subgroupB_iff`,
  `TauCeti.TitsSystem.isSpherical_subgroupB_iff_finite_weylGroup`,
  `TauCeti.TitsSystem.isSpherical_standardParabolic`,
  `TauCeti.TitsSystem.isSpherical_map_conj_standardParabolic`
- `Rat.instNontrivialUnits`, `TauCeti.glTwoFlagClass`, `TauCeti.glTwoOrbitRep`,
  `TauCeti.glTitsCosetEquivCompleteFlag`, `TauCeti.glTwoTorusFlagOrbitEquivFinThree`,
  `TauCeti.isSpherical_glTitsSystem_one_diagonalTorus`,
  `TauCeti.card_orbitQuotient_glTwo_diagonalTorus`,
  `TauCeti.infinite_orbitQuotient_glThree_diagonalTorus`,
  `TauCeti.not_isSpherical_glTitsSystem_two_diagonalTorus`,
  `TauCeti.not_isSpherical_glTitsSystem_one_bot`, `TauCeti.exists_isSpherical_glTwo_rat`,
  `TauCeti.exists_not_isSpherical_glTwo_rat`,
  `TauCeti.not_isSpherical_glTitsSystem_two_diagonalTorus_rat`
-/

@[expose] public section

open scoped Pointwise

/-! ### Spherical Subgroups of Tits Systems -/

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G]

/-- A subgroup $H \le G$ is **spherical** with respect to a Tits system $T = (G, B, N, S)$ if $H$
has finitely many orbits on the complete flag coset space $G / B$, i.e. the orbit quotient
$(G / B) / H$ is finite. -/
def IsSpherical (T : TitsSystem G) (H : Subgroup G) : Prop :=
  Finite (MulAction.orbitRel.Quotient H (G ⧸ T.subgroupB))

/-- Definitional equality unfolding `TauCeti.TitsSystem.IsSpherical` to finiteness of the orbit
quotient $(G / B) / H$. -/
theorem isSpherical_def (T : TitsSystem G) (H : Subgroup G) :
    T.IsSpherical H = Finite (MulAction.orbitRel.Quotient H (G ⧸ T.subgroupB)) := rfl

/-- Simplification characterization of `TauCeti.TitsSystem.IsSpherical`: a subgroup $H \le G$ is
spherical with respect to `T` if and only if $(G / B) / H$ is finite. -/
@[simp, grind =]
theorem isSpherical_iff (T : TitsSystem G) (H : Subgroup G) :
    T.IsSpherical H ↔ Finite (MulAction.orbitRel.Quotient H (G ⧸ T.subgroupB)) := Iff.rfl

end TauCeti.TitsSystem

/-! ### Four-Way Orbit-Coset Reciprocity and Subgroup Monotonicity -/

namespace Subgroup

variable {G : Type*} [Group G]

/-- Canonical reciprocity equivalence $(G / H) / K \simeq (G / K) / H$ between $K$-orbits on
$G / H$ and $H$-orbits on $G / K$, obtained by composing
`PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit` with double-coset inversion
`PaperLib.DoubleCoset.quotientInvEquiv`. -/
noncomputable def leftCosetOrbitSwapEquiv (K H : Subgroup G) :
    MulAction.orbitRel.Quotient K (G ⧸ H) ≃ MulAction.orbitRel.Quotient H (G ⧸ K) :=
  ((PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H K).symm.trans
    (PaperLib.DoubleCoset.quotientInvEquiv K H)).trans
    (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit K H)

/-- Definitional unfolding of `Subgroup.leftCosetOrbitSwapEquiv` as the composite of
`PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit` and `PaperLib.DoubleCoset.quotientInvEquiv`. -/
theorem leftCosetOrbitSwapEquiv_def (K H : Subgroup G) :
    leftCosetOrbitSwapEquiv K H =
      ((PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H K).symm.trans
        (PaperLib.DoubleCoset.quotientInvEquiv K H)).trans
        (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit K H) := rfl

/-- Action of `Subgroup.leftCosetOrbitSwapEquiv` on a generator coset: sends $K \cdot (g H)$ to
$H \cdot (g^{-1} K)$. -/
@[simp, grind =]
theorem leftCosetOrbitSwapEquiv_mk (K H : Subgroup G) (g : G) :
    leftCosetOrbitSwapEquiv K H (Quotient.mk'' (g : G ⧸ H)) =
      Quotient.mk'' ((g⁻¹ : G) : G ⧸ K) := by simp [leftCosetOrbitSwapEquiv]

/-- The inverse of `Subgroup.leftCosetOrbitSwapEquiv K H` is
`Subgroup.leftCosetOrbitSwapEquiv H K`. -/
@[simp]
theorem leftCosetOrbitSwapEquiv_symm (K H : Subgroup G) :
    (leftCosetOrbitSwapEquiv K H).symm = leftCosetOrbitSwapEquiv H K := by
  ext q; induction q using Quotient.inductionOn' with | h c =>
  induction c using QuotientGroup.induction_on with | H g =>
  exact (leftCosetOrbitSwapEquiv K H).symm_apply_eq.mpr (by simp)

/-- Canonical equivalence $(G / H) / K \simeq ((G / K) \times (G / H)) / G$ between $K$-orbits on
$G / H$ and diagonal $G$-orbits on $(G / K) \times (G / H)$, obtained by composing
`PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit` with `TauCeti.doubleCosetEquivOrbitQuotient`. -/
noncomputable def leftCosetOrbitEquivProdOrbit (K H : Subgroup G) :
    MulAction.orbitRel.Quotient K (G ⧸ H) ≃ MulAction.orbitRel.Quotient G ((G ⧸ K) × (G ⧸ H)) :=
  (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H K).symm.trans
    (TauCeti.doubleCosetEquivOrbitQuotient K H)

/-- Definitional unfolding of `Subgroup.leftCosetOrbitEquivProdOrbit` via
`PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit` and `TauCeti.doubleCosetEquivOrbitQuotient`. -/
theorem leftCosetOrbitEquivProdOrbit_def (K H : Subgroup G) :
    leftCosetOrbitEquivProdOrbit K H =
      (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H K).symm.trans
        (TauCeti.doubleCosetEquivOrbitQuotient K H) := rfl

/-- Action of `Subgroup.leftCosetOrbitEquivProdOrbit` on a generator coset: sends $K \cdot (g H)$
to the diagonal $G$-orbit $G \cdot (1 K, g H)$. -/
@[simp, grind =]
theorem leftCosetOrbitEquivProdOrbit_mk (K H : Subgroup G) (g : G) :
    leftCosetOrbitEquivProdOrbit K H (Quotient.mk'' (g : G ⧸ H)) =
      Quotient.mk'' (((1 : G) : G ⧸ K), (g : G ⧸ H)) := by
  rw [leftCosetOrbitEquivProdOrbit, Equiv.trans_apply,
    PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit_symm_mk,
    ← DoubleCoset.flagOrbitEquivDoubleCoset_symm_eq, DoubleCoset.flagOrbitEquivDoubleCoset_symm_mk]

/-- Action of `(Subgroup.leftCosetOrbitEquivProdOrbit K H).symm` on a generator pair: sends the
diagonal $G$-orbit $G \cdot (g_1 K, g_2 H)$ to $K \cdot (g_1^{-1} g_2 H)$. -/
@[simp, grind =]
theorem leftCosetOrbitEquivProdOrbit_symm_mk (K H : Subgroup G) (g₁ g₂ : G) :
    (leftCosetOrbitEquivProdOrbit K H).symm (Quotient.mk'' ((g₁ : G ⧸ K), (g₂ : G ⧸ H))) =
      Quotient.mk'' ((g₁⁻¹ * g₂ : G) : G ⧸ H) := by
  apply (leftCosetOrbitEquivProdOrbit K H).injective
  rw [Equiv.apply_symm_apply, leftCosetOrbitEquivProdOrbit_mk]
  exact Quotient.sound' ⟨g₁, Prod.ext (by simp) (by simp)⟩

/-- Natural projection $(G / H_1) / K_1 \to (G / H_2) / K_2$ sending $K_1 \cdot (g H_1)$ to
$K_2 \cdot (g H_2)$ for subgroup inclusions $K_1 \le K_2$ and $H_1 \le H_2$, obtained by composing
`DoubleCoset.quotientMapOfLELeft` and `DoubleCoset.quotientMapOfLERight` with
`PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit`. -/
noncomputable def leftCosetOrbitMapOfLE {K₁ K₂ H₁ H₂ : Subgroup G} (hK : K₁ ≤ K₂) (hH : H₁ ≤ H₂) :
    MulAction.orbitRel.Quotient K₁ (G ⧸ H₁) → MulAction.orbitRel.Quotient K₂ (G ⧸ H₂) :=
  (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H₂ K₂) ∘
    (DoubleCoset.quotientMapOfLERight K₂ hH) ∘ (DoubleCoset.quotientMapOfLELeft hK H₁) ∘
    (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H₁ K₁).symm

/-- Definitional unfolding of `Subgroup.leftCosetOrbitMapOfLE` via double-coset inclusion maps. -/
theorem leftCosetOrbitMapOfLE_def {K₁ K₂ H₁ H₂ : Subgroup G} (hK : K₁ ≤ K₂) (hH : H₁ ≤ H₂) :
    leftCosetOrbitMapOfLE hK hH =
      (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H₂ K₂) ∘
        (DoubleCoset.quotientMapOfLERight K₂ hH) ∘ (DoubleCoset.quotientMapOfLELeft hK H₁) ∘
        (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H₁ K₁).symm := rfl

/-- Action of `Subgroup.leftCosetOrbitMapOfLE` on a generator coset: sends $K_1 \cdot (g H_1)$ to
$K_2 \cdot (g H_2)$. -/
@[simp, grind =]
theorem leftCosetOrbitMapOfLE_mk {K₁ K₂ H₁ H₂ : Subgroup G} (hK : K₁ ≤ K₂) (hH : H₁ ≤ H₂)
    (g : G) :
    leftCosetOrbitMapOfLE hK hH (Quotient.mk'' (g : G ⧸ H₁)) =
      Quotient.mk'' (g : G ⧸ H₂) := by simp [leftCosetOrbitMapOfLE]

/-- For reflexive subgroup inclusions $K \le K$ and $H \le H$, `Subgroup.leftCosetOrbitMapOfLE`
is the identity map. -/
@[simp]
theorem leftCosetOrbitMapOfLE_refl (K H : Subgroup G) :
    leftCosetOrbitMapOfLE (le_refl K) (le_refl H) = id := by
  ext q; induction q using Quotient.inductionOn' with | h c =>
  induction c using QuotientGroup.induction_on with | H g =>
  exact leftCosetOrbitMapOfLE_mk (le_refl K) (le_refl H) g

/-- Functoriality of `Subgroup.leftCosetOrbitMapOfLE` under transitive subgroup inclusions
$K_1 \le K_2 \le K_3$ and $H_1 \le H_2 \le H_3$. -/
theorem leftCosetOrbitMapOfLE_comp {K₁ K₂ K₃ H₁ H₂ H₃ : Subgroup G}
    (hK₁ : K₁ ≤ K₂) (hK₂ : K₂ ≤ K₃) (hH₁ : H₁ ≤ H₂) (hH₂ : H₂ ≤ H₃) :
    leftCosetOrbitMapOfLE (hK₁.trans hK₂) (hH₁.trans hH₂) =
      leftCosetOrbitMapOfLE hK₂ hH₂ ∘ leftCosetOrbitMapOfLE hK₁ hH₁ := by
  ext q; induction q using Quotient.inductionOn' with | h c =>
  induction c using QuotientGroup.induction_on with | H g =>
  change leftCosetOrbitMapOfLE (hK₁.trans hK₂) (hH₁.trans hH₂) (Quotient.mk'' (g : G ⧸ H₁)) =
    leftCosetOrbitMapOfLE hK₂ hH₂ (leftCosetOrbitMapOfLE hK₁ hH₁ (Quotient.mk'' (g : G ⧸ H₁)))
  rw [leftCosetOrbitMapOfLE_mk, leftCosetOrbitMapOfLE_mk, leftCosetOrbitMapOfLE_mk]

/-- The projection `Subgroup.leftCosetOrbitMapOfLE` induced by subgroup inclusions $K_1 \le K_2$
and $H_1 \le H_2$ is surjective. -/
theorem leftCosetOrbitMapOfLE_surjective {K₁ K₂ H₁ H₂ : Subgroup G}
    (hK : K₁ ≤ K₂) (hH : H₁ ≤ H₂) : Function.Surjective (leftCosetOrbitMapOfLE hK hH) := by
  intro q; induction q using Quotient.inductionOn' with | h c =>
  induction c using QuotientGroup.induction_on with | H g =>
  exact ⟨Quotient.mk'' (g : G ⧸ H₁), leftCosetOrbitMapOfLE_mk hK hH g⟩

end Subgroup

/-! ### Fibered Borel Orbit Decomposition on Group Actions -/

namespace MulAction

variable {G : Type*} [Group G] (B : Subgroup G) (X : Type*) [MulAction G X]

/-- Dependent-sum decomposition $X / B \simeq \bigsqcup_{\mathcal{O} \in X / G} (\mathcal{O} / B)$
of the $B$-orbit quotient on a left $G$-set $X$ over the $G$-orbit quotient $X / G$. -/
def orbitQuotientSubgroupEquivSigma :
    MulAction.orbitRel.Quotient B X ≃
      Σ O : MulAction.orbitRel.Quotient G X, MulAction.orbitRel.Quotient B O.orbit where
  toFun q := Quotient.liftOn' q
    (fun x ↦ (⟨Quotient.mk'' x, Quotient.mk'' ⟨x, mem_orbit_self x⟩⟩ :
      Σ O : MulAction.orbitRel.Quotient G X, MulAction.orbitRel.Quotient B O.orbit))
    fun x y hxy ↦ by
      let Ox : MulAction.orbitRel.Quotient G X := Quotient.mk'' x
      let Oy : MulAction.orbitRel.Quotient G X := Quotient.mk'' y
      have hG : Ox = Oy := orbitRel.quotient_eq_of_quotient_subgroup_eq' (Quotient.sound' hxy)
      have hmem : x ∈ Oy.orbit := orbitRel.Quotient.mem_orbit.mpr hG
      have hsub : (Quotient.mk'' (⟨x, hmem⟩ : Oy.orbit) : MulAction.orbitRel.Quotient B Oy.orbit) =
          Quotient.mk'' ⟨y, mem_orbit_self y⟩ := by
        rcases hxy with ⟨b, rfl⟩; exact Quotient.sound' ⟨b, rfl⟩
      refine Sigma.ext hG ?_
      have hkey : ∀ (O₁ O₂ : MulAction.orbitRel.Quotient G X) (_ : O₁ = O₂) (hx₁ : x ∈ O₁.orbit)
          (hx₂ : x ∈ O₂.orbit) (hy₂ : y ∈ O₂.orbit),
          (Quotient.mk'' (⟨x, hx₂⟩ : O₂.orbit) : MulAction.orbitRel.Quotient B O₂.orbit) =
            Quotient.mk'' ⟨y, hy₂⟩ →
          (Quotient.mk'' (⟨x, hx₁⟩ : O₁.orbit) : MulAction.orbitRel.Quotient B O₁.orbit) ≍
            (Quotient.mk'' (⟨y, hy₂⟩ : O₂.orbit) : MulAction.orbitRel.Quotient B O₂.orbit) := by
        rintro O₁ _ rfl _ _ _ h; exact heq_of_eq h
      exact hkey Ox Oy hG (mem_orbit_self x) hmem (mem_orbit_self y) hsub
  invFun p := Quotient.liftOn' p.2
    (fun y : p.1.orbit ↦ (Quotient.mk'' (y : X) : MulAction.orbitRel.Quotient B X))
    fun _ _ hab ↦ orbitRel.Quotient.subgroup_quotient_eq_iff.mp (Quotient.sound' hab)
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv p := by
    rcases p with ⟨O, q⟩; induction q using Quotient.inductionOn' with | h y =>
    rcases y with ⟨x, hx⟩
    have hO : (Quotient.mk'' x : MulAction.orbitRel.Quotient G X) = O :=
      orbitRel.Quotient.mem_orbit.mp hx
    subst hO; rfl

/-- Definitional formula for `MulAction.orbitQuotientSubgroupEquivSigma` in terms of the chosen
quotient representative `q.out`. -/
theorem orbitQuotientSubgroupEquivSigma_def (q : MulAction.orbitRel.Quotient B X) :
    orbitQuotientSubgroupEquivSigma B X q =
      ⟨Quotient.mk'' q.out,
        Quotient.mk'' ⟨q.out, by rw [orbitRel.Quotient.orbit_mk]; exact mem_orbit_self q.out⟩⟩ := by
  conv_lhs => rw [← Quotient.out_eq' q]
  rfl

variable {X}

/-- Action of `MulAction.orbitQuotientSubgroupEquivSigma` on an orbit class $B \cdot x$: maps it
to the dependent pair $(G \cdot x, B \cdot x)$. -/
@[simp, grind =]
theorem orbitQuotientSubgroupEquivSigma_mk (x : X) :
    orbitQuotientSubgroupEquivSigma B X (Quotient.mk'' x) =
      ⟨Quotient.mk'' x, Quotient.mk'' ⟨x, mem_orbit_self x⟩⟩ := rfl

/-- Action of `(MulAction.orbitQuotientSubgroupEquivSigma B X).symm` on a pair $(O, B \cdot y)$:
returns the ambient orbit class $B \cdot y \in X / B$. -/
@[simp, grind =]
theorem orbitQuotientSubgroupEquivSigma_symm_apply
    (O : MulAction.orbitRel.Quotient G X) (y : O.orbit) :
    (orbitQuotientSubgroupEquivSigma B X).symm ⟨O, Quotient.mk'' y⟩ = Quotient.mk'' (y : X) := rfl

private lemma orbitEquivQuotientStabilizer_smul_eq (x : X) (g : G) :
    orbitEquivQuotientStabilizer G x ⟨g • x, mem_orbit x g⟩ = (g : G ⧸ MulAction.stabilizer G x) :=
  (orbitEquivQuotientStabilizer G x).symm.injective (by rw [Equiv.symm_apply_apply]; rfl)

/-- Canonical equivalence $\mathcal{O}_x / B \simeq (G / G_x) / B$ between $B$-orbits on the
$G$-orbit $\mathcal{O}_x = G \cdot x$ and $B$-orbits on the left coset space
$G / \mathrm{Stab}_G(x)$. -/
noncomputable def orbitSubgroupEquivLeftCosetOrbit (x : X) :
    MulAction.orbitRel.Quotient B (MulAction.orbit G x) ≃
      MulAction.orbitRel.Quotient B (G ⧸ MulAction.stabilizer G x) :=
  Quotient.congr (orbitEquivQuotientStabilizer G x) fun a b ↦ by
    rcases a with ⟨_, ⟨g₁, rfl⟩⟩; rcases b with ⟨_, ⟨g₂, rfl⟩⟩
    rw [orbitEquivQuotientStabilizer_smul_eq x g₁, orbitEquivQuotientStabilizer_smul_eq x g₂,
      orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · have hk' : (k : G) • (g₂ • x) = g₁ • x := congrArg Subtype.val hk
      rw [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
        mem_stabilizer_iff, mul_inv_rev, mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff, hk']
    · rw [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
        mem_stabilizer_iff, mul_inv_rev, mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff] at hk
      exact Subtype.ext hk.symm

/-- Definitional formula for `MulAction.orbitSubgroupEquivLeftCosetOrbit` in terms of the chosen
quotient representative `q.out` and `MulAction.orbitEquivQuotientStabilizer`. -/
theorem orbitSubgroupEquivLeftCosetOrbit_def (x : X)
    (q : MulAction.orbitRel.Quotient B (MulAction.orbit G x)) :
    orbitSubgroupEquivLeftCosetOrbit B x q =
      Quotient.mk'' (orbitEquivQuotientStabilizer G x q.out) := by
  conv_lhs => rw [← Quotient.out_eq' q]
  rfl

/-- Action of `MulAction.orbitSubgroupEquivLeftCosetOrbit` on a translated point $g \cdot x$: sends
$B \cdot (g \cdot x)$ to $B \cdot (g \mathrm{Stab}_G(x))$. -/
@[simp, grind =]
theorem orbitSubgroupEquivLeftCosetOrbit_mk_smul (x : X) (g : G) :
    orbitSubgroupEquivLeftCosetOrbit B x
        (Quotient.mk'' (⟨g • x, mem_orbit x g⟩ : MulAction.orbit G x)) =
      Quotient.mk'' (g : G ⧸ MulAction.stabilizer G x) := by
  change Quotient.mk'' (orbitEquivQuotientStabilizer G x ⟨g • x, mem_orbit x g⟩) = _
  rw [orbitEquivQuotientStabilizer_smul_eq]

/-- Action of `(MulAction.orbitSubgroupEquivLeftCosetOrbit B x).symm` on a coset orbit: sends
$B \cdot (g \mathrm{Stab}_G(x))$ to $B \cdot (g \cdot x)$. -/
@[simp, grind =]
theorem orbitSubgroupEquivLeftCosetOrbit_symm_mk (x : X) (g : G) :
    (orbitSubgroupEquivLeftCosetOrbit B x).symm
        (Quotient.mk'' (g : G ⧸ MulAction.stabilizer G x)) =
      Quotient.mk'' (⟨g • x, mem_orbit x g⟩ : MulAction.orbit G x) :=
  (orbitSubgroupEquivLeftCosetOrbit B x).symm_apply_eq.mpr
    (orbitSubgroupEquivLeftCosetOrbit_mk_smul B x g).symm

/-- Canonical equivalence $\mathcal{O}_x / B \simeq B \backslash G / G_x$ between $B$-orbits on the
$G$-orbit $\mathcal{O}_x = G \cdot x$ and double cosets $B \backslash G / \mathrm{Stab}_G(x)$. -/
noncomputable def orbitSubgroupEquivDoubleCoset (x : X) :
    MulAction.orbitRel.Quotient B (MulAction.orbit G x) ≃
      DoubleCoset.Quotient (B : Set G) (MulAction.stabilizer G x) :=
  (orbitSubgroupEquivLeftCosetOrbit B x).trans
    (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit (MulAction.stabilizer G x) B).symm

/-- Definitional unfolding of `MulAction.orbitSubgroupEquivDoubleCoset` as the composite of
`MulAction.orbitSubgroupEquivLeftCosetOrbit` and
`PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit`. -/
theorem orbitSubgroupEquivDoubleCoset_def (x : X) :
    orbitSubgroupEquivDoubleCoset B x =
      (orbitSubgroupEquivLeftCosetOrbit B x).trans
        (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit (MulAction.stabilizer G x) B).symm :=
  rfl

/-- Action of `MulAction.orbitSubgroupEquivDoubleCoset` on a translated point $g \cdot x$: sends
$B \cdot (g \cdot x)$ to the double coset $B g \mathrm{Stab}_G(x)$. -/
@[simp, grind =]
theorem orbitSubgroupEquivDoubleCoset_mk_smul (x : X) (g : G) :
    orbitSubgroupEquivDoubleCoset B x
        (Quotient.mk'' (⟨g • x, mem_orbit x g⟩ : MulAction.orbit G x)) =
      DoubleCoset.mk B (MulAction.stabilizer G x) g := by simp [orbitSubgroupEquivDoubleCoset]

/-- Action of `(MulAction.orbitSubgroupEquivDoubleCoset B x).symm` on a double coset: sends
$B g \mathrm{Stab}_G(x)$ to the orbit class $B \cdot (g \cdot x)$. -/
@[simp, grind =]
theorem orbitSubgroupEquivDoubleCoset_symm_mk (x : X) (g : G) :
    (orbitSubgroupEquivDoubleCoset B x).symm (DoubleCoset.mk B (MulAction.stabilizer G x) g) =
      Quotient.mk'' (⟨g • x, mem_orbit x g⟩ : MulAction.orbit G x) := by
  simp [orbitSubgroupEquivDoubleCoset]

variable (X)

/-- Fibered finiteness criterion: the $B$-orbit quotient $X / B$ on a left $G$-set $X$ is finite
if and only if the $G$-orbit quotient $X / G$ is finite and every stabilizer double-coset space
$B \backslash G / \mathrm{Stab}_G(x)$ ($x \in X$) is finite. -/
theorem finite_orbitQuotient_subgroup_iff :
    Finite (MulAction.orbitRel.Quotient B X) ↔
      Finite (MulAction.orbitRel.Quotient G X) ∧
        ∀ x : X, Finite (DoubleCoset.Quotient (B : Set G) (MulAction.stabilizer G x)) := by
  rw [(orbitQuotientSubgroupEquivSigma B X).finite_iff]
  refine ⟨fun h ↦ ⟨?_, fun x ↦ ?_⟩, fun ⟨hG, hfib⟩ ↦ ?_⟩
  · refine Finite.of_surjective
      (Sigma.fst : (Σ O : MulAction.orbitRel.Quotient G X,
        MulAction.orbitRel.Quotient B O.orbit) → MulAction.orbitRel.Quotient G X) fun O ↦ ?_
    obtain ⟨y, hy⟩ := O.nonempty_orbit; exact ⟨⟨O, Quotient.mk'' ⟨y, hy⟩⟩, rfl⟩
  · rw [← (orbitSubgroupEquivDoubleCoset B x).finite_iff]
    let Ox : MulAction.orbitRel.Quotient G X := Quotient.mk'' x
    exact Finite.of_injective
      (fun q ↦ (⟨Ox, q⟩ : Σ O : MulAction.orbitRel.Quotient G X,
        MulAction.orbitRel.Quotient B O.orbit))
      fun _ _ heq ↦ eq_of_heq (Sigma.ext_iff.mp heq).2
  · have : ∀ O : MulAction.orbitRel.Quotient G X,
        Finite (MulAction.orbitRel.Quotient B O.orbit) := fun O ↦ by
      induction O using Quotient.inductionOn' with | h x =>
      have := hfib x; exact (orbitSubgroupEquivDoubleCoset B x).finite_iff.mpr this
    exact Finite.instSigma

end MulAction

/-! ### Equivalent Characterizations and Permanence of Spherical Subgroups -/

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- Reciprocity characterization: a subgroup $H \le G$ is spherical if and only if the Borel
subgroup $B$ has finitely many orbits on $G / H$. -/
theorem isSpherical_iff_finite_orbit_borel (H : Subgroup G) :
    T.IsSpherical H ↔ Finite (MulAction.orbitRel.Quotient T.subgroupB (G ⧸ H)) :=
  (Subgroup.leftCosetOrbitSwapEquiv H T.subgroupB).finite_iff

/-- Double-coset characterization: a subgroup $H \le G$ is spherical if and only if the
double-coset space $B \backslash G / H$ is finite. -/
theorem isSpherical_iff_finite_doubleCoset (H : Subgroup G) :
    T.IsSpherical H ↔ Finite (DoubleCoset.Quotient (T.subgroupB : Set G) H) :=
  (T.isSpherical_iff_finite_orbit_borel H).trans
    (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H T.subgroupB).symm.finite_iff

/-- Diagonal-orbit characterization: a subgroup $H \le G$ is spherical if and only if $G$ has
finitely many diagonal orbits on $(G / B) \times (G / H)$. -/
theorem isSpherical_iff_finite_orbit_prod (H : Subgroup G) :
    T.IsSpherical H ↔ Finite (MulAction.orbitRel.Quotient G ((G ⧸ T.subgroupB) × (G ⧸ H))) :=
  (T.isSpherical_iff_finite_orbit_borel H).trans
    (Subgroup.leftCosetOrbitEquivProdOrbit T.subgroupB H).finite_iff

/-- Parabolic flag characterization: a subgroup $H \le G$ is spherical if and only if $H$ has
finitely many orbits on every standard partial flag coset space $G / P_J$ ($J \subseteq S$). -/
theorem isSpherical_iff_forall_standardParabolic (H : Subgroup G) :
    T.IsSpherical H ↔
      ∀ J : Set T.simple, Finite (MulAction.orbitRel.Quotient H (G ⧸ T.standardParabolic J)) := by
  refine ⟨fun h J ↦ ?_, fun h ↦ ?_⟩
  · have : Finite (MulAction.orbitRel.Quotient H (G ⧸ T.subgroupB)) := h
    exact Finite.of_surjective
      (Subgroup.leftCosetOrbitMapOfLE (le_refl H) (T.subgroupB_le_standardParabolic J))
      (Subgroup.leftCosetOrbitMapOfLE_surjective (le_refl H) (T.subgroupB_le_standardParabolic J))
  · have h0 := h ∅; rwa [T.standardParabolic_empty] at h0

/-- Five-way equivalence of sphericity for a subgroup $H \le G$ of a Tits system $(G, B, N, S)$:
(1) $H$ is spherical ($(G / B) / H$ is finite);
(2) $(G / H) / B$ is finite;
(3) $B \backslash G / H$ is finite;
(4) $((G / B) \times (G / H)) / G$ is finite;
(5) $(G / P_J) / H$ is finite for every subset $J \subseteq S$. -/
theorem isSpherical_tfae (H : Subgroup G) :
    List.TFAE
      [T.IsSpherical H,
       Finite (MulAction.orbitRel.Quotient T.subgroupB (G ⧸ H)),
       Finite (DoubleCoset.Quotient (T.subgroupB : Set G) H),
       Finite (MulAction.orbitRel.Quotient G ((G ⧸ T.subgroupB) × (G ⧸ H))),
       ∀ J : Set T.simple, Finite (MulAction.orbitRel.Quotient H (G ⧸ T.standardParabolic J))] := by
  tfae_have 1 ↔ 2 := T.isSpherical_iff_finite_orbit_borel H
  tfae_have 1 ↔ 3 := T.isSpherical_iff_finite_doubleCoset H
  tfae_have 1 ↔ 4 := T.isSpherical_iff_finite_orbit_prod H
  tfae_have 1 ↔ 5 := T.isSpherical_iff_forall_standardParabolic H
  tfae_finish

variable {T}

/-- Every overgroup $H' \ge H$ of a spherical subgroup $H \le G$ is spherical. -/
theorem IsSpherical.mono {H H' : Subgroup G} (h : H ≤ H') (hH : T.IsSpherical H) :
    T.IsSpherical H' := by
  have : Finite (MulAction.orbitRel.Quotient H (G ⧸ T.subgroupB)) := hH
  exact Finite.of_surjective (Subgroup.leftCosetOrbitMapOfLE h (le_refl T.subgroupB))
    (Subgroup.leftCosetOrbitMapOfLE_surjective h (le_refl T.subgroupB))

/-- Finite-index subgroup descent: if $H \le H' \le G$ has finite quotient $H' / (H \cap H')$ and
$H'$ is spherical, then $H$ is spherical. -/
theorem IsSpherical.of_le_of_finite_quotient {H H' : Subgroup G} (hle : H ≤ H')
    [Finite (H' ⧸ H.subgroupOf H')] (hH' : T.IsSpherical H') : T.IsSpherical H := by
  have : Finite (MulAction.orbitRel.Quotient H' (G ⧸ T.subgroupB)) := hH'
  refine Finite.of_surjective
    (fun p : MulAction.orbitRel.Quotient H' (G ⧸ T.subgroupB) × (H' ⧸ H.subgroupOf H') ↦
      TauCeti.orbitOfCosetTranslate p.1.out p.2) fun q ↦ ?_
  induction q using Quotient.inductionOn' with | h x =>
  let q' : MulAction.orbitRel.Quotient H' (G ⧸ T.subgroupB) :=
    Subgroup.leftCosetOrbitMapOfLE hle (le_refl T.subgroupB) (Quotient.mk'' x)
  have hx_eq : q' = Quotient.mk'' x := by
    induction x using QuotientGroup.induction_on with | H g =>
    exact Subgroup.leftCosetOrbitMapOfLE_mk hle (le_refl T.subgroupB) g
  obtain ⟨h', hh'⟩ := MulAction.mem_orbit_iff.mp
    (Quotient.exact' (hx_eq.symm.trans (Quotient.out_eq' q').symm))
  refine ⟨⟨q', QuotientGroup.mk h'⁻¹⟩, ?_⟩
  change TauCeti.orbitOfCosetTranslate q'.out (QuotientGroup.mk h'⁻¹) = _
  rw [TauCeti.orbitOfCosetTranslate_mk, Subgroup.coe_inv, inv_inv, ← Subgroup.smul_def, hh']

variable (T)

/-- Conjugation invariance: for every $g \in G$, the conjugate subgroup $g H g^{-1}$ is spherical
if and only if $H$ is spherical. -/
theorem isSpherical_map_conj_iff (H : Subgroup G) (g : G) :
    T.IsSpherical (H.map (MulAut.conj g).toMonoidHom) ↔ T.IsSpherical H := by
  rw [T.isSpherical_iff_finite_doubleCoset, T.isSpherical_iff_finite_doubleCoset]
  have heq : H.map (MulAut.conj g).toMonoidHom = H.map ((MulAut.conj g⁻¹).symm : G →* G) := by
    ext x; simp
  rw [heq]
  exact (DoubleCoset.quotientConjRight T.subgroupB H g⁻¹).symm.finite_iff

/-- Conjugate Borel orbit finiteness: for every $g \in G$, the conjugate Borel subgroup
$g B g^{-1}$ has finitely many orbits on $G / H$ if and only if $H$ is spherical. -/
theorem finite_orbitQuotient_map_conj_subgroupB_iff (H : Subgroup G) (g : G) :
    Finite (MulAction.orbitRel.Quotient (T.subgroupB.map (MulAut.conj g).toMonoidHom) (G ⧸ H)) ↔
      T.IsSpherical H := by
  rw [T.isSpherical_iff_finite_doubleCoset,
    ← (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H
      (T.subgroupB.map (MulAut.conj g).toMonoidHom)).finite_iff]
  exact (PaperLib.DoubleCoset.quotientConjLeft T.subgroupB H g).symm.finite_iff

/-- Bruhat sphericity criterion: the Borel subgroup $B$ is spherical if and only if the Weyl group
$W = N / (B \cap N)$ is finite. -/
theorem isSpherical_subgroupB_iff_finite_weylGroup :
    T.IsSpherical T.subgroupB ↔ Finite T.WeylGroup :=
  (T.isSpherical_iff_finite_doubleCoset T.subgroupB).trans
    (PaperLib.TitsSystem.bruhatDoubleCosetEquiv T).symm.finite_iff

/-- When the Weyl group $W$ is finite, every standard parabolic subgroup $P_J$ ($J \subseteq S$) is
spherical. -/
theorem isSpherical_standardParabolic [Finite T.WeylGroup] (J : Set T.simple) :
    T.IsSpherical (T.standardParabolic J) :=
  (T.isSpherical_subgroupB_iff_finite_weylGroup.mpr inferInstance).mono
    (T.subgroupB_le_standardParabolic J)

/-- When the Weyl group $W$ is finite, every parabolic subgroup $g P_J g^{-1}$ conjugate to a
standard parabolic $P_J$ ($J \subseteq S$, $g \in G$) is spherical. -/
theorem isSpherical_map_conj_standardParabolic [Finite T.WeylGroup] (J : Set T.simple) (g : G) :
    T.IsSpherical ((T.standardParabolic J).map (MulAut.conj g).toMonoidHom) :=
  (T.isSpherical_map_conj_iff (T.standardParabolic J) g).mpr (T.isSpherical_standardParabolic J)

end TauCeti.TitsSystem

/-! ### Torus Sphericity Dichotomy Between $\mathrm{GL}_2(k)$ and $\mathrm{GL}_3(k)$ -/

namespace Rat

/-- The unit group $\mathbb{Q}^\times$ is nontrivial, witnessed by $1 \ne -1$. -/
instance instNontrivialUnits : Nontrivial ℚˣ where
  exists_pair_ne := ⟨1, -1, by decide⟩

end Rat

namespace TauCeti

private lemma quotientEquivOfEq_mk {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : H₁ = H₂) (g : G) :
    Equiv.cast (congrArg (G ⧸ ·) h) (QuotientGroup.mk g) = QuotientGroup.mk g := by subst h; rfl

section GLTwoHelpers

variable (k : Type*) [Field k]

/-- Orbit-class invariant $\mathrm{Fl}_2(k^2) \to \mathrm{Fin}\,3$ sending a complete flag
$F_\bullet = (0, L, k^2)$ to $0$ if $(1, 0) \in L$, to $2$ if $(0, 1) \in L$, and to $1$
otherwise (when $L = k(1, c)$ with $c \in k^\times$). -/
noncomputable def glTwoFlagClass (F : Module.CompleteFlag k 2 (Fin 2 → k)) : Fin 3 := by
  classical
  exact if (![1, 0] : Fin 2 → k) ∈ F.subspace 1 then 0
    else if (![0, 1] : Fin 2 → k) ∈ F.subspace 1 then 2 else 1

/-- Definitional unfolding of `TauCeti.glTwoFlagClass` by the membership test of $(1, 0)$ and
$(0, 1)$ in the $1$-dimensional subspace `F.subspace 1`. -/
theorem glTwoFlagClass_def (F : Module.CompleteFlag k 2 (Fin 2 → k)) :
    glTwoFlagClass k F = by
      classical
      exact if (![1, 0] : Fin 2 → k) ∈ F.subspace 1 then 0
        else if (![0, 1] : Fin 2 → k) ∈ F.subspace 1 then 2 else 1 := rfl

/-- Explicit matrix representatives in $\mathrm{GL}_2(k)$ for the three diagonal-torus orbits on
$\mathrm{GL}_2(k) / B_2(k)$: the identity $1$ (line $k(1, 0)$), the lower-unitriangular
transvection $I_2 + E_{1, 0}$ (line $k(1, 1)$), and the coordinate swap (line $k(0, 1)$). -/
noncomputable def glTwoOrbitRep : Fin 3 → GL (Fin 2) k
  | 0 => 1
  | 1 => transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : k)
  | 2 => permutationGL (Equiv.swap (0 : Fin 2) 1)

/-- Evaluation of `TauCeti.glTwoOrbitRep` at $0$: the identity matrix in $\mathrm{GL}_2(k)$. -/
@[simp, grind =]
theorem glTwoOrbitRep_zero : glTwoOrbitRep k 0 = 1 := rfl

/-- Evaluation of `TauCeti.glTwoOrbitRep` at $1$: the lower-unitriangular transvection
`transvectionUnit _ 1` in $\mathrm{GL}_2(k)$. -/
@[simp, grind =]
theorem glTwoOrbitRep_one :
    glTwoOrbitRep k 1 = transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : k) := rfl

/-- Evaluation of `TauCeti.glTwoOrbitRep` at $2$: the coordinate-swap permutation matrix in
$\mathrm{GL}_2(k)$. -/
@[simp, grind =]
theorem glTwoOrbitRep_two :
    glTwoOrbitRep k 2 = permutationGL (Equiv.swap (0 : Fin 2) 1) := rfl

private lemma e0_mem_stdCompleteFlag_one :
    (![1, 0] : Fin 2 → k) ∈ (Module.stdCompleteFlag k 2).subspace 1 := by
  rw [Module.mem_stdCompleteFlag_subspace_iff]; intro j hj; fin_cases j <;> [simp at hj; rfl]

private lemma stdCompleteFlag_one_eq_span_e0 :
    (Module.stdCompleteFlag k 2).subspace 1 = Submodule.span k {![1, 0]} := by
  refine (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (e0_mem_stdCompleteFlag_one k)) ?_).symm
  rw [(Module.stdCompleteFlag k 2).finrank_subspace 1]
  exact finrank_span_singleton (K := k) (by intro h0; simpa using congr_fun h0 0)

private lemma single_mem_smul_diagGL_iff (i : Fin 2) (t : Fin 2 → kˣ)
    (F : Module.CompleteFlag k 2 (Fin 2 → k)) :
    Pi.single i (1 : k) ∈ ((diagGL t : GL (Fin 2) k) • F).subspace 1 ↔
      Pi.single i (1 : k) ∈ F.subspace 1 := by
  have himg : ∀ (s : Fin 2 → kˣ) (G : Module.CompleteFlag k 2 (Fin 2 → k)),
      Pi.single i (1 : k) ∈ G.subspace 1 →
        Pi.single i (1 : k) ∈ ((diagGL s : GL (Fin 2) k) • G).subspace 1 := fun s G hG ↦ by
    have heq : (diagGL s : Matrix (Fin 2) (Fin 2) k).mulVecLin (Pi.single i 1) =
        (s i : k) • Pi.single i (1 : k) := by
      ext j; fin_cases i <;> fin_cases j <;> simp [diagGL_coe, Matrix.mulVec_diagonal]
    refine (Submodule.smul_mem_iff _ (Units.ne_zero (s i))).mp ?_
    rw [← heq, Module.CompleteFlag.smul_subspace]; exact Submodule.mem_map_of_mem hG
  refine ⟨fun h ↦ ?_, himg t F⟩
  have h' := himg t⁻¹ ((diagGL t : GL (Fin 2) k) • F) h
  rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h'

private lemma glTwoFlagClass_smul_diagonalTorus (g : diagonalTorus k 2)
    (F : Module.CompleteFlag k 2 (Fin 2 → k)) :
    glTwoFlagClass k ((g : GL (Fin 2) k) • F) = glTwoFlagClass k F := by
  obtain ⟨t, ht⟩ := mem_diagonalTorus_iff_exists_diagGL.mp g.2
  have he0 : (![1, 0] : Fin 2 → k) = Pi.single 0 1 := by ext j; fin_cases j <;> rfl
  have he1 : (![0, 1] : Fin 2 → k) = Pi.single 1 1 := by ext j; fin_cases j <;> rfl
  rw [← ht]; classical
  simp only [glTwoFlagClass, he0, he1, single_mem_smul_diagGL_iff]

private lemma glTwoOrbitRep_smul_subspace_one (i : Fin 3) (v : Fin 2 → k)
    (hv : (glTwoOrbitRep k i : Matrix (Fin 2) (Fin 2) k).mulVecLin (![1, 0] : Fin 2 → k) = v) :
    (glTwoOrbitRep k i • Module.stdCompleteFlag k 2).subspace 1 = Submodule.span k {v} := by
  rw [Module.CompleteFlag.smul_subspace, stdCompleteFlag_one_eq_span_e0,
    Submodule.map_span, Set.image_singleton, hv]

private lemma not_mem_span_of_pair {u w : Fin 2 → k} (h : ∀ c : k, c • w = u → False) :
    u ∉ Submodule.span k {w} := fun hu ↦
  let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu; h c hc

private lemma glTwoFlagClass_smul_rep (i : Fin 3) :
    glTwoFlagClass k (glTwoOrbitRep k i • Module.stdCompleteFlag k 2) = i := by
  classical
  fin_cases i
  · change glTwoFlagClass k ((1 : GL (Fin 2) k) • _) = 0
    rw [one_smul, glTwoFlagClass,
      ite_eq_left_iff.mpr fun h ↦ (h (e0_mem_stdCompleteFlag_one k)).elim]
  · change glTwoFlagClass k (glTwoOrbitRep k 1 • Module.stdCompleteFlag k 2) = 1
    have hsub := glTwoOrbitRep_smul_subspace_one k 1 ![1, 1] (by
      ext j; fin_cases j <;>
        simp [glTwoOrbitRep, Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.single_apply])
    have hnot0 : (![1, 0] : Fin 2 → k) ∉
        (glTwoOrbitRep k 1 • Module.stdCompleteFlag k 2).subspace 1 :=
      hsub ▸ not_mem_span_of_pair k fun c hc ↦ one_ne_zero
        ((by simpa using congr_fun hc 0 : c = 1).symm.trans (by simpa using congr_fun hc 1))
    have hnot1 : (![0, 1] : Fin 2 → k) ∉
        (glTwoOrbitRep k 1 • Module.stdCompleteFlag k 2).subspace 1 :=
      hsub ▸ not_mem_span_of_pair k fun c hc ↦ one_ne_zero
        ((by simpa using congr_fun hc 1 : c = 1).symm.trans (by simpa using congr_fun hc 0))
    rw [glTwoFlagClass, ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim]
  · change glTwoFlagClass k (glTwoOrbitRep k 2 • Module.stdCompleteFlag k 2) = 2
    have hsub := glTwoOrbitRep_smul_subspace_one k 2 ![0, 1] (by
      ext j; fin_cases j <;> simp [glTwoOrbitRep, Matrix.mulVec, dotProduct])
    have hnot0 : (![1, 0] : Fin 2 → k) ∉
        (glTwoOrbitRep k 2 • Module.stdCompleteFlag k 2).subspace 1 :=
      hsub ▸ not_mem_span_of_pair k fun c hc ↦
        one_ne_zero (by simpa using congr_fun hc 0 : (0 : k) = 1).symm
    have hmem1 : (![0, 1] : Fin 2 → k) ∈
        (glTwoOrbitRep k 2 • Module.stdCompleteFlag k 2).subspace 1 :=
      hsub ▸ Submodule.mem_span_singleton_self _
    rw [glTwoFlagClass, ite_eq_right_iff.mpr fun h ↦ (hnot0 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hmem1).elim]

private lemma flag_eq_of_subspace_one_eq {F₁ F₂ : Module.CompleteFlag k 2 (Fin 2 → k)}
    (h : F₁.subspace 1 = F₂.subspace 1) : F₁ = F₂ := by
  ext i x; fin_cases i
  · change x ∈ F₁.subspace 0 ↔ x ∈ F₂.subspace 0; rw [F₁.subspace_zero, F₂.subspace_zero]
  · change x ∈ F₁.subspace 1 ↔ x ∈ F₂.subspace 1; rw [h]
  · change x ∈ F₁.subspace (Fin.last 2) ↔ x ∈ F₂.subspace (Fin.last 2)
    rw [F₁.subspace_last, F₂.subspace_last]

private lemma span_eq_subspace_one_of_mem {F : Module.CompleteFlag k 2 (Fin 2 → k)}
    {v : Fin 2 → k} (hv : v ∈ F.subspace 1) (hne : v ≠ 0) :
    Submodule.span k {v} = F.subspace 1 :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    ((finrank_span_singleton (K := k) hne).trans (F.finrank_subspace 1).symm)

private lemma exists_torus_smul_eq_rep (F : Module.CompleteFlag k 2 (Fin 2 → k)) :
    ∃ g : diagonalTorus k 2,
      (g : GL (Fin 2) k) • (glTwoOrbitRep k (glTwoFlagClass k F) • Module.stdCompleteFlag k 2) =
        F := by
  classical
  have hdim := F.finrank_subspace 1
  obtain ⟨v, hv_mem, hv_ne⟩ : ∃ v ∈ F.subspace 1, v ≠ 0 := by
    by_contra! hbot
    have heq : F.subspace 1 = ⊥ := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot k).mpr (hbot x hx)
    rw [heq, finrank_bot] at hdim; cases hdim
  by_cases h10 : (![1, 0] : Fin 2 → k) ∈ F.subspace 1
  · rw [show glTwoFlagClass k F = 0 by
      rw [glTwoFlagClass, ite_eq_left_iff.mpr fun h ↦ (h h10).elim]]
    refine ⟨1, flag_eq_of_subspace_one_eq k ?_⟩
    change ((1 : GL (Fin 2) k) • ((1 : GL (Fin 2) k) • Module.stdCompleteFlag k 2)).subspace 1 = _
    rw [one_smul, one_smul, stdCompleteFlag_one_eq_span_e0]
    exact span_eq_subspace_one_of_mem k h10 (by intro h; simpa using congr_fun h 0)
  · by_cases h01 : (![0, 1] : Fin 2 → k) ∈ F.subspace 1
    · rw [show glTwoFlagClass k F = 2 by
        rw [glTwoFlagClass, ite_eq_right_iff.mpr fun h ↦ (h10 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h01).elim]]
      refine ⟨1, flag_eq_of_subspace_one_eq k ?_⟩
      change ((1 : GL (Fin 2) k) • (glTwoOrbitRep k 2 • Module.stdCompleteFlag k 2)).subspace 1 = _
      rw [one_smul, glTwoOrbitRep_smul_subspace_one k 2 ![0, 1] (by
        ext j; fin_cases j <;> simp [glTwoOrbitRep, Matrix.mulVec, dotProduct])]
      exact span_eq_subspace_one_of_mem k h01 (by intro h; simpa using congr_fun h 1)
    · rw [show glTwoFlagClass k F = 1 by
        rw [glTwoFlagClass, ite_eq_right_iff.mpr fun h ↦ (h10 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h01 h).elim]]
      have hv0 : v 0 ≠ 0 := fun hv0_eq ↦ by
        have hv1_ne : v 1 ≠ 0 := fun hv1_eq ↦ hv_ne (by ext j; fin_cases j <;> assumption)
        have hve1 : v = v 1 • (![0, 1] : Fin 2 → k) := by ext j; fin_cases j <;> simp [hv0_eq]
        exact h01 ((Submodule.smul_mem_iff _ hv1_ne).mp (hve1 ▸ hv_mem))
      have hv1 : v 1 ≠ 0 := fun hv1_eq ↦ by
        have hve0 : v = v 0 • (![1, 0] : Fin 2 → k) := by ext j; fin_cases j <;> simp [hv1_eq]
        exact h10 ((Submodule.smul_mem_iff _ hv0).mp (hve0 ▸ hv_mem))
      let t : Fin 2 → kˣ := ![Units.mk0 (v 0) hv0, Units.mk0 (v 1) hv1]
      refine ⟨⟨diagGL t, mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t, rfl⟩⟩,
        flag_eq_of_subspace_one_eq k ?_⟩
      change (diagGL t • (glTwoOrbitRep k 1 • Module.stdCompleteFlag k 2)).subspace 1 = _
      rw [Module.CompleteFlag.smul_subspace, glTwoOrbitRep_smul_subspace_one k 1 ![1, 1] (by
          ext j; fin_cases j <;> simp [glTwoOrbitRep, Matrix.mulVec, dotProduct,
            Matrix.transvection, Matrix.single_apply]),
        Submodule.map_span, Set.image_singleton, ← span_eq_subspace_one_of_mem k hv_mem hv_ne]
      congr 2; ext j; fin_cases j <;> simp [t, Matrix.mulVec, dotProduct, diagGL_coe]

private noncomputable def glTwoLineFlag (c : k) : Module.CompleteFlag k 2 (Fin 2 → k) :=
  (Module.completeFlagTwoEquivGrassmannian (Module.finrank_fin_fun k)).symm
    ⟨Submodule.span k {![1, c]},
      finrank_span_singleton (K := k) (by intro h; simpa using congr_fun h 0)⟩

private lemma glTwoLineFlag_injective : Function.Injective (glTwoLineFlag k) := by
  intro c₁ c₂ h
  have hsub : Submodule.span k {![1, c₁]} = Submodule.span k {![1, c₂]} :=
    congr_fun (congrArg Module.CompleteFlag.subspace h) 1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hsub ▸ Submodule.subset_span rfl)
  have h0 : a = 1 := by simpa using congr_fun ha 0
  have h1 : a * c₂ = c₁ := by simpa using congr_fun ha 1
  exact (one_mul c₂ ▸ h0 ▸ h1).symm

end GLTwoHelpers

section GLTwoSpherical

variable (k : Type*) [Field k] [Nontrivial kˣ]

/-- Canonical $\mathrm{GL}_{n+1}(k)$-equivariant identification of the Tits-system Borel coset space
$\mathrm{GL}_{n+1}(k) / B_{n+1}(k)$ with `Module.CompleteFlag` over a field $k$ with
$|k^\times| \ge 2$ (`[Nontrivial kˣ]`). -/
noncomputable def glTitsCosetEquivCompleteFlag (n : ℕ) :
    (GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) ≃
      Module.CompleteFlag k (n + 1) (Fin (n + 1) → k) :=
  (Equiv.cast (congrArg (GL (Fin (n + 1)) k ⧸ ·)
    (glTitsSystem_subgroupB k n))).trans Module.CompleteFlag.equivQuotientUpperTriangular

/-- Definitional unfolding of `TauCeti.glTitsCosetEquivCompleteFlag` via `Equiv.cast` and
`Module.CompleteFlag.equivQuotientUpperTriangular` over a field $k$ with `[Nontrivial kˣ]`. -/
theorem glTitsCosetEquivCompleteFlag_def (n : ℕ) :
    glTitsCosetEquivCompleteFlag k n =
      (Equiv.cast (congrArg (GL (Fin (n + 1)) k ⧸ ·)
        (glTitsSystem_subgroupB k n))).trans Module.CompleteFlag.equivQuotientUpperTriangular := rfl

/-- Action of `TauCeti.glTitsCosetEquivCompleteFlag` on a coset `QuotientGroup.mk g`: sends
$g B_{n+1}(k)$ to the translated standard complete flag `g • Module.stdCompleteFlag k (n + 1)`. -/
@[simp, grind =]
theorem glTitsCosetEquivCompleteFlag_mk (n : ℕ) (g : GL (Fin (n + 1)) k) :
    glTitsCosetEquivCompleteFlag k n (QuotientGroup.mk g) =
      g • Module.stdCompleteFlag k (n + 1) := by
  rw [glTitsCosetEquivCompleteFlag, Equiv.trans_apply,
    quotientEquivOfEq_mk (glTitsSystem_subgroupB k n) g,
    Module.CompleteFlag.equivQuotientUpperTriangular_mk]

/-- Left $\mathrm{GL}_{n+1}(k)$-equivariance of `TauCeti.glTitsCosetEquivCompleteFlag` over a field
$k$ with `[Nontrivial kˣ]`. -/
@[simp, grind =]
theorem glTitsCosetEquivCompleteFlag_smul (n : ℕ) (g : GL (Fin (n + 1)) k)
    (q : GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) :
    glTitsCosetEquivCompleteFlag k n (g • q) = g • glTitsCosetEquivCompleteFlag k n q := by
  induction q using QuotientGroup.induction_on with | H h =>
  change glTitsCosetEquivCompleteFlag k n (QuotientGroup.mk (g * h)) =
    g • glTitsCosetEquivCompleteFlag k n (QuotientGroup.mk h)
  rw [glTitsCosetEquivCompleteFlag_mk, glTitsCosetEquivCompleteFlag_mk, mul_smul]

private lemma injective_orbit_of_completeFlag {n : ℕ} {H : Subgroup (GL (Fin (n + 1)) k)}
    (f : k → Module.CompleteFlag k (n + 1) (Fin (n + 1) → k))
    (hf : ∀ (c₁ c₂ : k) (h : H), (h : GL (Fin (n + 1)) k) • f c₂ = f c₁ → c₁ = c₂) :
    Function.Injective (fun c : k ↦ Quotient.mk''
      ((glTitsCosetEquivCompleteFlag k n).symm (f c)) :
      k → MulAction.orbitRel.Quotient H (GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB)) := by
  intro c₁ c₂ h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact' h :
    ((glTitsCosetEquivCompleteFlag k n).symm (f c₁)) ∈
      MulAction.orbit H ((glTitsCosetEquivCompleteFlag k n).symm (f c₂)))
  have hflag := congrArg (glTitsCosetEquivCompleteFlag k n) hg
  rw [Subgroup.smul_def, glTitsCosetEquivCompleteFlag_smul, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at hflag
  exact hf c₁ c₂ g hflag

/-- Explicit equivalence $(\mathrm{GL}_2(k) / B_2(k)) / T_2(k) \simeq \mathrm{Fin}\,3$ classifying
the three orbits of the diagonal torus $T_2(k)$ on the complete flag coset space of
$\mathrm{GL}_2(k)$ over any field $k$ with $|k^\times| \ge 2$. -/
noncomputable def glTwoTorusFlagOrbitEquivFinThree :
    MulAction.orbitRel.Quotient (diagonalTorus k 2)
      (Matrix.GeneralLinearGroup (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB) ≃ Fin 3 where
  toFun q := Quotient.liftOn' q (fun c ↦ glTwoFlagClass k (glTitsCosetEquivCompleteFlag k 1 c))
    fun a b hab ↦ by
      rcases hab with ⟨t, rfl⟩
      change glTwoFlagClass k (glTitsCosetEquivCompleteFlag k 1 ((t : GL (Fin 2) k) • b)) = _
      rw [glTitsCosetEquivCompleteFlag_smul, glTwoFlagClass_smul_diagonalTorus]
  invFun i := Quotient.mk'' (QuotientGroup.mk (glTwoOrbitRep k i))
  left_inv q := by
    induction q using Quotient.inductionOn' with | h c =>
    induction c using QuotientGroup.induction_on with | H g =>
    change Quotient.mk'' (QuotientGroup.mk (glTwoOrbitRep k (glTwoFlagClass k
      (glTitsCosetEquivCompleteFlag k 1 (QuotientGroup.mk g))))) =
        Quotient.mk'' (QuotientGroup.mk g)
    rw [glTitsCosetEquivCompleteFlag_mk]
    obtain ⟨t, ht⟩ := exists_torus_smul_eq_rep k (g • Module.stdCompleteFlag k 2)
    refine Quotient.sound' ⟨t⁻¹, (glTitsCosetEquivCompleteFlag k 1).injective ?_⟩
    change glTitsCosetEquivCompleteFlag k 1
      (((t⁻¹ : diagonalTorus k 2) : GL (Fin 2) k) • QuotientGroup.mk g) = _
    rw [glTitsCosetEquivCompleteFlag_smul, glTitsCosetEquivCompleteFlag_mk,
      glTitsCosetEquivCompleteFlag_mk]
    exact inv_smul_eq_iff.mpr ht.symm
  right_inv i := by
    change glTwoFlagClass k
      (glTitsCosetEquivCompleteFlag k 1 (QuotientGroup.mk (glTwoOrbitRep k i))) = i
    rw [glTitsCosetEquivCompleteFlag_mk, glTwoFlagClass_smul_rep]

/-- Definitional formula for `TauCeti.glTwoTorusFlagOrbitEquivFinThree` in terms of `q.out`,
`TauCeti.glTitsCosetEquivCompleteFlag`, and `TauCeti.glTwoFlagClass`. -/
theorem glTwoTorusFlagOrbitEquivFinThree_def
    (q : MulAction.orbitRel.Quotient (diagonalTorus k 2)
      (Matrix.GeneralLinearGroup (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB)) :
    glTwoTorusFlagOrbitEquivFinThree k q =
      glTwoFlagClass k (glTitsCosetEquivCompleteFlag k 1 q.out) := by
  conv_lhs => rw [← Quotient.out_eq' q]
  rfl

/-- Action of `TauCeti.glTwoTorusFlagOrbitEquivFinThree` on a generator orbit: sends
$T_2(k) \cdot (g B_2(k))$ to `glTwoFlagClass k (g • Module.stdCompleteFlag k 2)`. -/
@[simp, grind =]
theorem glTwoTorusFlagOrbitEquivFinThree_mk (g : GL (Fin 2) k) :
    glTwoTorusFlagOrbitEquivFinThree k
        (Quotient.mk'' (QuotientGroup.mk g : GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB)) =
      glTwoFlagClass k (g • Module.stdCompleteFlag k 2) := by
  change glTwoFlagClass k (glTitsCosetEquivCompleteFlag k 1 (QuotientGroup.mk g)) = _
  rw [glTitsCosetEquivCompleteFlag_mk]

/-- Action of `(TauCeti.glTwoTorusFlagOrbitEquivFinThree k).symm` on `i : Fin 3`: returns the
diagonal-torus orbit class of `glTwoOrbitRep k i` in $\mathrm{GL}_2(k) / B_2(k)$. -/
@[simp, grind =]
theorem glTwoTorusFlagOrbitEquivFinThree_symm_apply (i : Fin 3) :
    (glTwoTorusFlagOrbitEquivFinThree k).symm i =
      Quotient.mk'' (QuotientGroup.mk (glTwoOrbitRep k i) :
        GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB) := rfl

/-- Over any field $k$ with $|k^\times| \ge 2$, the diagonal torus $T_2(k)$ is a spherical subgroup
of $\mathrm{GL}_2(k)$ with respect to `TauCeti.glTitsSystem k 1`. -/
theorem isSpherical_glTitsSystem_one_diagonalTorus :
    (glTitsSystem k 1).IsSpherical (diagonalTorus k 2) :=
  (glTwoTorusFlagOrbitEquivFinThree k).finite_iff.mpr inferInstance

/-- Over any field $k$ with $|k^\times| \ge 2$, the diagonal torus $T_2(k)$ has exact orbit count
$|(\mathrm{GL}_2(k) / B_2(k)) / T_2(k)| = 3$. -/
theorem card_orbitQuotient_glTwo_diagonalTorus :
    Nat.card (MulAction.orbitRel.Quotient (diagonalTorus k 2)
      (Matrix.GeneralLinearGroup (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB)) = 3 := by
  rw [Nat.card_congr (glTwoTorusFlagOrbitEquivFinThree k), Nat.card_fin]

end GLTwoSpherical

section GLThreeHelpers

variable (k : Type*) [Field k]

private def glThreeLine : Submodule k (Fin 3 → k) := Submodule.span k {![1, 1, 1]}

private def glThreePlane (c : k) : Submodule k (Fin 3 → k) :=
  Submodule.span k {![1, 1, 1], ![0, 1, c]}

private lemma mem_glThreeLine_iff (v : Fin 3 → k) :
    v ∈ glThreeLine k ↔ ∃ a : k, v = a • (![1, 1, 1] : Fin 3 → k) := by
  rw [glThreeLine, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

private lemma mem_glThreePlane_iff (c : k) (v : Fin 3 → k) :
    v ∈ glThreePlane k c ↔
      ∃ a b : k, v = a • (![1, 1, 1] : Fin 3 → k) + b • (![0, 1, c] : Fin 3 → k) := by
  rw [glThreePlane, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩⟩

private lemma finrank_glThreeLine : Module.finrank k (glThreeLine k) = 1 :=
  finrank_span_singleton (K := k) (by intro h; simpa using congr_fun h 0)

private lemma finrank_glThreePlane (c : k) : Module.finrank k (glThreePlane k c) = 2 := by
  have hle : glThreeLine k < glThreePlane k c := by
    refine lt_of_le_of_ne (Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))
      fun heq ↦ ?_
    obtain ⟨a, ha⟩ := (mem_glThreeLine_iff k _).mp
      (heq.symm ▸ Submodule.subset_span (Or.inr rfl) : (![0, 1, c] : Fin 3 → k) ∈ glThreeLine k)
    exact one_ne_zero ((by simpa using congr_fun ha 1 : (1 : k) = a).trans
      (by simpa using congr_fun ha 0 : (0 : k) = a).symm)
  have hlt_top : glThreePlane k c < ⊤ := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    obtain ⟨a, b, hab⟩ := (mem_glThreePlane_iff k c (![0, 0, 1] : Fin 3 → k)).mp
      (by rw [heq]; trivial)
    have h0 : (0 : k) = a := by simpa using congr_fun hab 0
    have h1 : (0 : k) = a + b := by simpa using congr_fun hab 1
    have h2 : (1 : k) = a + b * c := by simpa using congr_fun hab 2
    rw [← h0, zero_add] at h1 h2; rw [← h1, zero_mul] at h2; exact one_ne_zero h2
  have h1 := Submodule.finrank_lt_finrank_of_lt hle
  have h2 := Submodule.finrank_lt_finrank_of_lt (s := glThreePlane k c) (t := ⊤) hlt_top
  rw [finrank_glThreeLine] at h1; rw [finrank_top, Module.finrank_fin_fun] at h2; omega

private noncomputable def glThreeFamilyFlag (c : k) : Module.CompleteFlag k 3 (Fin 3 → k) where
  subspace := ![⊥, glThreeLine k, glThreePlane k c, ⊤]
  subspace_zero := rfl
  subspace_last := rfl
  mono i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.reduceAdd, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.reduceFinMk, Matrix.cons_val, bot_le, le_top, le_refl] at hij ⊢
    · exact absurd hij (by decide)
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  finrank_subspace i := by
    fin_cases i
    · exact finrank_bot k (Fin 3 → k)
    · exact finrank_glThreeLine k
    · exact finrank_glThreePlane k c
    · exact (finrank_top k (Fin 3 → k)).trans (Module.finrank_fin_fun k)

private lemma eq_of_torus_smul_glThreeFamilyFlag {c c' : k} {g : diagonalTorus k 3}
    (h : (g : GL (Fin 3) k) • glThreeFamilyFlag k c = glThreeFamilyFlag k c') : c = c' := by
  obtain ⟨t, ht⟩ := mem_diagonalTorus_iff_exists_diagGL.mp g.2
  have hsub1 := congr_fun (congrArg Module.CompleteFlag.subspace h) 1
  have hsub2 := congr_fun (congrArg Module.CompleteFlag.subspace h) 2
  rw [Module.CompleteFlag.smul_subspace, ← ht] at hsub1 hsub2
  change (glThreeLine k).map (diagGL t : Matrix (Fin 3) (Fin 3) k).mulVecLin =
    glThreeLine k at hsub1
  change (glThreePlane k c).map (diagGL t : Matrix (Fin 3) (Fin 3) k).mulVecLin =
    glThreePlane k c' at hsub2
  obtain ⟨a, ha⟩ := (mem_glThreeLine_iff k _).mp
    (hsub1 ▸ Submodule.mem_map_of_mem (Submodule.subset_span rfl))
  have ht0 : (t 0 : k) = a := by simpa [diagGL_coe, Matrix.mulVec_diagonal] using congr_fun ha 0
  have ht1 : (t 1 : k) = a := by simpa [diagGL_coe, Matrix.mulVec_diagonal] using congr_fun ha 1
  have ht2 : (t 2 : k) = a := by simpa [diagGL_coe, Matrix.mulVec_diagonal] using congr_fun ha 2
  obtain ⟨u, v, huv⟩ := (mem_glThreePlane_iff k c' _).mp
    (hsub2 ▸ Submodule.mem_map_of_mem (Submodule.subset_span (Or.inr rfl)))
  have hu0 : (0 : k) = u := by simpa [diagGL_coe, Matrix.mulVec_diagonal] using congr_fun huv 0
  have hv1 : (t 1 : k) = u + v := by
    simpa [diagGL_coe, Matrix.mulVec_diagonal] using congr_fun huv 1
  have hc2 : (t 2 : k) * c = u + v * c' := by
    simpa [diagGL_coe, Matrix.mulVec_diagonal] using congr_fun huv 2
  rw [← hu0, zero_add] at hv1 hc2; rw [ht1] at hv1; rw [ht2, ← hv1] at hc2
  exact mul_left_cancel₀ (ht0 ▸ Units.ne_zero (t 0)) hc2

end GLThreeHelpers

section InfiniteFieldNonSphericity

variable (k : Type*) [Field k] [Nontrivial kˣ] [Infinite k]

/-- Over an infinite field $k$ (with `[Nontrivial kˣ]`), the diagonal-torus orbit quotient
$(\mathrm{GL}_3(k) / B_3(k)) / T_3(k)$ is infinite, witnessed by the injective family of complete
flags $\mathcal{F}_c = (0, k(1, 1, 1), k(1, 1, 1) \oplus k(0, 1, c), k^3)$ ($c \in k$). -/
theorem infinite_orbitQuotient_glThree_diagonalTorus :
    Infinite (MulAction.orbitRel.Quotient (diagonalTorus k 3)
      (Matrix.GeneralLinearGroup (Fin 3) k ⧸ (glTitsSystem k 2).subgroupB)) :=
  Infinite.of_injective _ (injective_orbit_of_completeFlag k (glThreeFamilyFlag k)
    fun _ _ _ h ↦ (eq_of_torus_smul_glThreeFamilyFlag k h).symm)

/-- Over an infinite field $k$ (with `[Nontrivial kˣ]`), the diagonal torus $T_3(k)$ is not
spherical in $\mathrm{GL}_3(k)$ with respect to `TauCeti.glTitsSystem k 2`. -/
theorem not_isSpherical_glTitsSystem_two_diagonalTorus :
    ¬ (glTitsSystem k 2).IsSpherical (diagonalTorus k 3) := fun hfin ↦ by
  have : Finite (MulAction.orbitRel.Quotient (diagonalTorus k 3)
    (GL (Fin 3) k ⧸ (glTitsSystem k 2).subgroupB)) := hfin
  have := infinite_orbitQuotient_glThree_diagonalTorus k
  exact not_finite (MulAction.orbitRel.Quotient (diagonalTorus k 3)
    (GL (Fin 3) k ⧸ (glTitsSystem k 2).subgroupB))

/-- Over an infinite field $k$ (with `[Nontrivial kˣ]`), the trivial subgroup $\bot \le
\mathrm{GL}_2(k)$ is not spherical with respect to `TauCeti.glTitsSystem k 1`. -/
theorem not_isSpherical_glTitsSystem_one_bot :
    ¬ (glTitsSystem k 1).IsSpherical ⊥ := fun hfin ↦ by
  have : Finite (MulAction.orbitRel.Quotient (⊥ : Subgroup (GL (Fin 2) k))
    (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB)) := hfin
  have : Infinite (MulAction.orbitRel.Quotient (⊥ : Subgroup (GL (Fin 2) k))
      (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB)) :=
    Infinite.of_injective _ (injective_orbit_of_completeFlag k (glTwoLineFlag k) fun _ _ g h ↦ by
      rw [Subgroup.mem_bot.mp g.2, one_smul] at h; exact (glTwoLineFlag_injective k h).symm)
  exact not_finite (MulAction.orbitRel.Quotient (⊥ : Subgroup (GL (Fin 2) k))
    (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB))

end InfiniteFieldNonSphericity

section RatWitnesses

/-- Concrete nontrivial positive witness over $\mathbb{Q}$: the diagonal torus $T_2(\mathbb{Q})$ is
spherical in $\mathrm{GL}_2(\mathbb{Q})$ (which is a nontrivial group). -/
theorem exists_isSpherical_glTwo_rat :
    Nontrivial (GL (Fin 2) ℚ) ∧ ∃ H : Subgroup (GL (Fin 2) ℚ), (glTitsSystem ℚ 1).IsSpherical H :=
  ⟨PaperLib.nontrivial_gl_fin_succ ℚ 1, diagonalTorus ℚ 2,
    isSpherical_glTitsSystem_one_diagonalTorus ℚ⟩

/-- Concrete nontrivial negative witness over $\mathbb{Q}$: the trivial subgroup of
$\mathrm{GL}_2(\mathbb{Q})$ is not spherical. -/
theorem exists_not_isSpherical_glTwo_rat :
    Nontrivial (GL (Fin 2) ℚ) ∧
      ∃ H : Subgroup (GL (Fin 2) ℚ), ¬ (glTitsSystem ℚ 1).IsSpherical H :=
  ⟨PaperLib.nontrivial_gl_fin_succ ℚ 1, ⊥, not_isSpherical_glTitsSystem_one_bot ℚ⟩

/-- Concrete nontrivial witness over $\mathbb{Q}$ for non-sphericity of the rank-$3$ diagonal torus
$T_3(\mathbb{Q})$ in $\mathrm{GL}_3(\mathbb{Q})$. -/
theorem not_isSpherical_glTitsSystem_two_diagonalTorus_rat :
    Nontrivial (GL (Fin 3) ℚ) ∧ ¬ (glTitsSystem ℚ 2).IsSpherical (diagonalTorus ℚ 3) :=
  ⟨PaperLib.nontrivial_gl_fin_succ ℚ 2, not_isSpherical_glTitsSystem_two_diagonalTorus ℚ⟩

end RatWitnesses

end TauCeti
