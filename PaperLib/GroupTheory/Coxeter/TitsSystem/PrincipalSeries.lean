module

public import PaperLib.GroupTheory.Coxeter.TitsSystem.SplitBNPair
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.HarishChandra.Basic
public import TauCeti.RepresentationTheory.Induction.LinearCharacter

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RepresentationTheory.Induction.Mackey.Split

/-!
# Principal-Series Deligne–Lusztig Characters and the Mackey–Bruhat Formula

This module develops Harish-Chandra principal-series representations, zero-dimensional
Deligne–Lusztig characters, and the Mackey–Bruhat intertwining and irreducibility theory on top of
`PaperLib.GroupTheory.Coxeter.TitsSystem.SplitBNPair`:

- **Borel inflation and principal series**: for any Borel unipotent complement $U$ of $T = B \cap N$
  in $B$, `PaperLib.TitsSystem.HasUnipotentComplement.inflateLinearChar`
  ($\tilde{\theta} = \theta \circ \pi : B \to k^\times$), the commutative-ring module
  `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesRep`
  ($I_B^G(\theta) = k[G] \otimes_{k[B]} k_{\tilde{\theta}}$), the finite-index field representation
  `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesFDRep` of degree $[G : B]$, and the
  forgetful isomorphism `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesForgetIso`.
- **Weyl group action on torus characters**: `PaperLib.TitsSystem.weylCharacterMulAction` and
  `PaperLib.TitsSystem.weylCharacterMulDistribMulAction`, defining $({}^w \theta)(t) =
  \theta(\dot{w}^{-1} t \dot{w})$ on $\mathrm{Hom}(T, M)$ for any commutative monoid $M$.
- **Right torus translation and zero-dimensional Deligne–Lusztig characters**:
  `PaperLib.TitsSystem.HasUnipotentComplement.torusRightTrans` ($x U \mapsto x t U$ on $G / U$),
  `PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZero` ($R_T^G(\theta)$), and
  `PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZeroClassFunction`.
- **Harish-Chandra identification and torus-dual completeness**:
  `PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZero_eq_indClassFun` ($R_T^G(\theta) =
  \mathrm{Ind}_B^G(\tilde{\theta})$ over any commutative ring with $\lvert T \rvert \in k^\times$)
  and `PaperLib.TitsSystem.HasUnipotentComplement.sum_deligneLusztigZero`
  ($\sum_{\theta \in \mathrm{Hom}(T, k^\times)} R_T^G(\theta) = \mathrm{Ind}_U^G(1)$).
- **Mackey–Bruhat inner product and irreducibility**: for split $(B, N)$-pairs,
  `PaperLib.TitsSystem.IsSplit.finrank_hom_principalSeriesFDRep`,
  `PaperLib.TitsSystem.IsSplit.characterPairing_deligneLusztigZero`, and
  `PaperLib.TitsSystem.IsSplit.simple_principalSeriesFDRep_iff` ($I_B^G(\theta)$ simple iff
  $\mathrm{Stab}_W(\theta) = \bot$), instantiated on $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$
  under `PaperLib.*`.

## Main declarations

- `PaperLib.TitsSystem.HasUnipotentComplement.inflateLinearChar`,
  `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesRep`,
  `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesFDRep`,
  `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesForgetIso`: Borel inflation and
  Harish-Chandra principal series.
- `PaperLib.TitsSystem.weylCharacterMulAction`,
  `PaperLib.TitsSystem.weylCharacterMulDistribMulAction`: Weyl action on $\mathrm{Hom}(T, M)$.
- `PaperLib.TitsSystem.HasUnipotentComplement.torusRightTrans`,
  `PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZero`,
  `PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZeroClassFunction`: zero-dimensional
  Deligne–Lusztig class function.
- `PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZero_eq_indClassFun`,
  `PaperLib.TitsSystem.HasUnipotentComplement.sum_deligneLusztigZero`: Harish-Chandra identification
  and torus-dual completeness.
- `PaperLib.TitsSystem.IsSplit.finrank_hom_principalSeriesFDRep`,
  `PaperLib.TitsSystem.IsSplit.characterPairing_deligneLusztigZero`,
  `PaperLib.TitsSystem.IsSplit.simple_principalSeriesFDRep_iff`: Mackey–Bruhat inner product and
  irreducibility criterion, witnessed on $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ via
  `PaperLib.simple_principalSeriesFDRep_gl2ZMod3RegularTorusChar` and
  `PaperLib.not_simple_principalSeriesFDRep_gl2ZMod3_one`.

## References

- R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  John Wiley & Sons, 1993.
- F. Digne and J. Michel, *Representations of Finite Groups of Lie Type*,
  Cambridge University Press, 1991 (DOI 10.1017/cbo9781139172417).
- P. Deligne and G. Lusztig, *Representations of Reductive Groups Over Finite Fields*,
  Annals of Mathematics 103 (1976), 103–161 (DOI 10.2307/1971021).
- C. W. Curtis, N. Iwahori, and R. W. Kilmoyer, *Hecke algebras and characters of parabolic type
  of finite group with $(B, N)$-pairs*, Publ. Math. IHÉS 40 (1971), 81–116
  (DOI 10.1007/bf02684695).
- J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977
  (DOI 10.1007/978-1-4684-9458-7).
-/

public section

open CategoryTheory
open scoped Pointwise

namespace PaperLib

open TauCeti

namespace TitsSystem

section InflationAndPrincipalSeries

universe u v

variable {k : Type u} {G : Type v} [Group G] {T : TitsSystem G} {U : Subgroup G}

namespace HasUnipotentComplement

/-- **Borel inflation** $\tilde{\theta} = \theta \circ \pi : B \to k^\times$ of a torus linear
character $\theta : T \to k^\times$ across the canonical torus projection $\pi : B \to T$ of a
Borel unipotent complement $U$ to $T = B \cap N$ in $B$. -/
noncomputable def inflateLinearChar [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) : T.subgroupB →* kˣ :=
  θ.comp hU.torusProj

/-- Definitional equality for `PaperLib.TitsSystem.HasUnipotentComplement.inflateLinearChar`. -/
lemma inflateLinearChar_def [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) : hU.inflateLinearChar θ = θ.comp hU.torusProj := (rfl)

/-- Evaluating `inflateLinearChar θ` at $b \in B$ applies $\theta$ to `torusProj b`. -/
@[simp, grind =]
theorem inflateLinearChar_apply [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) (b : T.subgroupB) :
    hU.inflateLinearChar θ b = θ (hU.torusProj b) := (rfl)

/-- On elements of the torus $T \le B$, `inflateLinearChar θ` restricts to $\theta$. -/
theorem inflateLinearChar_torus [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) (t : torusSubgroup T)
    (ht : (t : G) ∈ T.subgroupB := (mem_torusSubgroup_iff.mp t.2).1) :
    hU.inflateLinearChar θ ⟨t, ht⟩ = θ t := by
  rw [hU.inflateLinearChar_apply, hU.torusProj_torus]

/-- On elements of the unipotent complement $U \le B$, `inflateLinearChar θ` is trivial. -/
theorem inflateLinearChar_of_mem_u [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) {b : T.subgroupB} (hb : (b : G) ∈ U) :
    hU.inflateLinearChar θ b = 1 := by
  rw [hU.inflateLinearChar_apply, hU.torusProj_eq_one_iff.mpr hb, map_one]

/-- Inflating the trivial torus character across `torusProj` gives the trivial character of $B$. -/
@[simp]
theorem inflateLinearChar_one [CommRing k] (hU : HasUnipotentComplement T U) :
    hU.inflateLinearChar (1 : torusSubgroup T →* kˣ) = 1 := MonoidHom.ext fun _ ↦ by simp

/-- **Harish-Chandra principal-series representation** $I_B^G(\theta) =
\mathrm{Ind}_B^G(k_{\tilde{\theta}}) = k[G] \otimes_{k[B]} k_{\tilde{\theta}}$ attached to a torus
linear character $\theta : T \to k^\times$ over any commutative ring $k$ and arbitrary group $G$
equipped with a Borel unipotent complement $U$. -/
noncomputable def principalSeriesRep [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) : Rep.{max u v} k G :=
  Rep.ind T.subgroupB.subtype (Rep.res hU.torusProj (Rep.of (Representation.ofLinearCharacter θ)))

/-- Definitional equality for `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesRep`. -/
lemma principalSeriesRep_def [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) :
    hU.principalSeriesRep θ =
      Rep.ind T.subgroupB.subtype
        (Rep.res hU.torusProj (Rep.of (Representation.ofLinearCharacter θ))) := (rfl)

/-- The Harish-Chandra principal-series representation $I_B^G(\theta)$ coincides with induction
from $B$ to $G$ of the one-dimensional Borel-inflated representation $k_{\tilde{\theta}}$. -/
@[simp]
theorem principalSeriesRep_eq_ind [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) :
    hU.principalSeriesRep θ =
      Rep.ind T.subgroupB.subtype
        (Rep.of (Representation.ofLinearCharacter (hU.inflateLinearChar θ))) := by
  have heq :
      Rep.res hU.torusProj (Rep.of (Representation.ofLinearCharacter θ)) =
        Rep.of (Representation.ofLinearCharacter (hU.inflateLinearChar θ)) := by
    rw [hU.inflateLinearChar_def, ← Representation.ofLinearCharacter_comp]
  rw [hU.principalSeriesRep_def, heq]

/-- **Finite-dimensional Harish-Chandra principal-series representation** $I_B^G(\theta) =
\mathrm{Ind}_B^G(k_{\tilde{\theta}})$ over a field $k$ when the Borel subgroup $B$ has finite index
in $G$. -/
noncomputable def principalSeriesFDRep [Field k] [T.subgroupB.FiniteIndex]
    (hU : HasUnipotentComplement T U) (θ : torusSubgroup T →* kˣ) : FDRep k G :=
  indFDRep (FDRep.ofLinearCharacter (hU.inflateLinearChar θ))

/-- Definitional equality for `PaperLib.TitsSystem.HasUnipotentComplement.principalSeriesFDRep`. -/
lemma principalSeriesFDRep_def [Field k] [T.subgroupB.FiniteIndex]
    (hU : HasUnipotentComplement T U) (θ : torusSubgroup T →* kˣ) :
    hU.principalSeriesFDRep θ = indFDRep (FDRep.ofLinearCharacter (hU.inflateLinearChar θ)) := (rfl)

/-- When $B$ has finite index in $G$, the $k$-dimension of `principalSeriesFDRep θ` equals
$[G : B]$. -/
@[simp]
theorem finrank_principalSeriesFDRep [Field k] [T.subgroupB.FiniteIndex]
    (hU : HasUnipotentComplement T U) (θ : torusSubgroup T →* kˣ) :
    Module.finrank k (hU.principalSeriesFDRep θ) = T.subgroupB.index := by
  rw [hU.principalSeriesFDRep_def, finrank_indFDRep_ofLinearCharacter]

end HasUnipotentComplement

end InflationAndPrincipalSeries

section HarishChandraBridge

universe u

variable {k G : Type u} [Group G] {T : TitsSystem G} {U : Subgroup G}

namespace HasUnipotentComplement

/-- When $k$ and $G$ lie in the same universe, `principalSeriesRep` is definitionally
`Rep.harishChandraInd` applied to `Representation.ofLinearCharacter θ`. -/
theorem principalSeriesRep_eq_harishChandraInd [CommRing k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) :
    hU.principalSeriesRep θ =
      (Rep.harishChandraInd.{0} k T.subgroupB hU.torusProj).obj
        (Rep.of (Representation.ofLinearCharacter θ)) := (rfl)

/-- Forgetting finite-dimensionality on `FDRep.ofLinearCharacter (hU.inflateLinearChar θ)` yields
`Rep.of (Representation.ofLinearCharacter (hU.inflateLinearChar θ))`. -/
theorem forget_ofLinearCharacter_eq [Field k] (hU : HasUnipotentComplement T U)
    (θ : torusSubgroup T →* kˣ) :
    (forget₂ (FDRep k T.subgroupB) (Rep k T.subgroupB)).obj
        (FDRep.ofLinearCharacter (hU.inflateLinearChar θ)) =
      Rep.of (Representation.ofLinearCharacter (hU.inflateLinearChar θ)) := by
  rw [FDRep.ofLinearCharacter_def]; rfl

/-- Forgetting finite-dimensionality identifies `principalSeriesFDRep` with `principalSeriesRep`
(and hence with `Rep.harishChandraInd` applied to `Representation.ofLinearCharacter θ`). -/
noncomputable def principalSeriesForgetIso [Field k] [T.subgroupB.FiniteIndex]
    (hU : HasUnipotentComplement T U) (θ : torusSubgroup T →* kˣ) :
    (forget₂ (FDRep k G) (Rep k G)).obj (hU.principalSeriesFDRep θ) ≅
      hU.principalSeriesRep θ :=
  (forget₂ (FDRep k G) (Rep k G)).mapIso (eqToIso (hU.principalSeriesFDRep_def θ)) ≪≫
    indFDRepForgetIso (FDRep.ofLinearCharacter (hU.inflateLinearChar θ)) ≪≫
    (Rep.indFunctor k T.subgroupB.subtype).mapIso (eqToIso (hU.forget_ofLinearCharacter_eq θ)) ≪≫
    eqToIso (hU.principalSeriesRep_eq_ind θ).symm

/-- Definitional expansion of `principalSeriesForgetIso` as a composite of `indFDRepForgetIso`
with functorial `eqToIso` identifications. -/
theorem principalSeriesForgetIso_def [Field k] [T.subgroupB.FiniteIndex]
    (hU : HasUnipotentComplement T U) (θ : torusSubgroup T →* kˣ) :
    hU.principalSeriesForgetIso θ =
      (forget₂ (FDRep k G) (Rep k G)).mapIso (eqToIso (hU.principalSeriesFDRep_def θ)) ≪≫
        indFDRepForgetIso (FDRep.ofLinearCharacter (hU.inflateLinearChar θ)) ≪≫
        (Rep.indFunctor k T.subgroupB.subtype).mapIso
          (eqToIso (hU.forget_ofLinearCharacter_eq θ)) ≪≫
        eqToIso (hU.principalSeriesRep_eq_ind θ).symm :=
  (rfl)

/-- Forward morphism of `principalSeriesForgetIso`. -/
@[simp]
theorem principalSeriesForgetIso_hom [Field k] [T.subgroupB.FiniteIndex]
    (hU : HasUnipotentComplement T U) (θ : torusSubgroup T →* kˣ) :
    (hU.principalSeriesForgetIso θ).hom =
      (forget₂ (FDRep k G) (Rep k G)).map (eqToHom (hU.principalSeriesFDRep_def θ)) ≫
        (indFDRepForgetIso (FDRep.ofLinearCharacter (hU.inflateLinearChar θ))).hom ≫
        (Rep.indFunctor k T.subgroupB.subtype).map
          (eqToHom (hU.forget_ofLinearCharacter_eq θ)) ≫
        eqToHom (hU.principalSeriesRep_eq_ind θ).symm := by
  simp only [hU.principalSeriesForgetIso_def, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]

/-- Inverse morphism of `principalSeriesForgetIso`. -/
@[simp]
theorem principalSeriesForgetIso_inv [Field k] [T.subgroupB.FiniteIndex]
    (hU : HasUnipotentComplement T U) (θ : torusSubgroup T →* kˣ) :
    (hU.principalSeriesForgetIso θ).inv =
      eqToHom (hU.principalSeriesRep_eq_ind θ) ≫
        (Rep.indFunctor k T.subgroupB.subtype).map
          (eqToHom (hU.forget_ofLinearCharacter_eq θ).symm) ≫
        (indFDRepForgetIso (FDRep.ofLinearCharacter (hU.inflateLinearChar θ))).inv ≫
        (forget₂ (FDRep k G) (Rep k G)).map (eqToHom (hU.principalSeriesFDRep_def θ).symm) := by
  simp only [hU.principalSeriesForgetIso_def, Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv,
    Category.assoc]

end HasUnipotentComplement

end HarishChandraBridge

section WeylCharacterAction

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- Conjugation automorphism of the torus subgroup $T = B \cap N$ induced by $n \in N$, sending
$t \mapsto n^{-1} t n$. -/
def weylConjTorusHom (n : T.subgroupN) : torusSubgroup T →* torusSubgroup T where
  toFun t := ⟨(n : G)⁻¹ * (t : G) * (n : G), inv_conj_mem_torusSubgroup n t.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

/-- Underlying ambient group element of `weylConjTorusHom T n t`. -/
@[simp]
theorem coe_weylConjTorusHom_apply {T : TitsSystem G} (n : T.subgroupN) (t : torusSubgroup T) :
    (weylConjTorusHom T n t : G) = (n : G)⁻¹ * (t : G) * (n : G) := (rfl)

/-- **Weyl group action on torus characters**: for any commutative monoid $M$, the Weyl group
$W = N / (B \cap N)$ acts on $\mathrm{Hom}(T, M)$ via $({}^{\dot{w} T}\theta)(t) =
\theta(\dot{w}^{-1} t \dot{w})$, well-defined without assuming $T$ commutative. -/
instance weylCharacterMulAction {M : Type*} [CommMonoid M] :
    MulAction T.WeylGroup (torusSubgroup T →* M) where
  smul w θ :=
    Quotient.liftOn' w (fun n : T.subgroupN ↦ θ.comp (weylConjTorusHom T n)) fun n₁ n₂ h ↦ by
      have hzB : (n₁ : G)⁻¹ * (n₂ : G) ∈ T.subgroupB :=
        (T.mem_intersection (n₁⁻¹ * n₂)).mp (QuotientGroup.leftRel_apply.mp h)
      let z : torusSubgroup T :=
        ⟨(n₁ : G)⁻¹ * (n₂ : G), mem_torusSubgroup_iff.mpr ⟨hzB, mul_mem (inv_mem n₁.2) n₂.2⟩⟩
      ext t
      let t₁ : torusSubgroup T := weylConjTorusHom T n₁ t
      have hrel : weylConjTorusHom T n₂ t * z⁻¹ = z⁻¹ * t₁ := Subtype.ext <| by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, coe_weylConjTorusHom_apply]
        change (n₂ : G)⁻¹ * (t : G) * (n₂ : G) * ((n₁ : G)⁻¹ * (n₂ : G))⁻¹ =
          ((n₁ : G)⁻¹ * (n₂ : G))⁻¹ * ((n₁ : G)⁻¹ * (t : G) * (n₁ : G))
        group
      have hmap := congrArg θ hrel
      rw [map_mul, map_mul, mul_comm (θ z⁻¹) (θ t₁)] at hmap
      have hcancel : θ (weylConjTorusHom T n₂ t) * (θ z⁻¹ * θ z) = θ t₁ * (θ z⁻¹ * θ z) := by
        rw [← mul_assoc, hmap, mul_assoc]
      have hz1 : θ z⁻¹ * θ z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [hz1, mul_one, mul_one] at hcancel
      exact hcancel.symm
  one_smul θ := by
    rw [← QuotientGroup.mk_one]
    exact MonoidHom.ext fun _ ↦ congrArg θ (Subtype.ext (by simp [coe_weylConjTorusHom_apply]))
  mul_smul w₁ w₂ θ := by
    obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective w₁
    obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective w₂
    rw [← QuotientGroup.mk_mul]
    exact MonoidHom.ext fun _ ↦
      congrArg θ (Subtype.ext (by simp [coe_weylConjTorusHom_apply, mul_assoc]))

/-- Evaluating the Weyl-conjugated character $({}^{\dot{w} T}\theta)$ at $t \in T$ applies $\theta$
to $\dot{w}^{-1} t \dot{w}$. -/
@[simp]
theorem weylCharacterSMul_mk_apply {T : TitsSystem G} {M : Type*} [CommMonoid M]
    (n : T.subgroupN) (θ : torusSubgroup T →* M) (t : torusSubgroup T) :
    ((QuotientGroup.mk n : T.WeylGroup) • θ) t =
      θ ⟨(n : G)⁻¹ * (t : G) * (n : G), inv_conj_mem_torusSubgroup n t.2⟩ := (rfl)

/-- For any commutative monoid $M$, the Weyl action on $\mathrm{Hom}(T, M)$ distributes over
pointwise multiplication of characters. -/
instance weylCharacterMulDistribMulAction {M : Type*} [CommMonoid M] :
    MulDistribMulAction T.WeylGroup (torusSubgroup T →* M) where
  smul_one w := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact MonoidHom.ext fun _ ↦ by rw [weylCharacterSMul_mk_apply, MonoidHom.one_apply,
      MonoidHom.one_apply]
  smul_mul w θ₁ θ₂ := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact MonoidHom.ext fun _ ↦ by rw [MonoidHom.mul_apply, weylCharacterSMul_mk_apply,
      weylCharacterSMul_mk_apply, weylCharacterSMul_mk_apply, MonoidHom.mul_apply]

/-- The Weyl group acts trivially on the trivial torus character. -/
theorem weylCharacterSMul_one {T : TitsSystem G} {M : Type*} [CommMonoid M] (w : T.WeylGroup) :
    w • (1 : torusSubgroup T →* M) = 1 := smul_one w

end WeylCharacterAction

section DeligneLusztigAndHarishChandra

variable {G : Type*} [Group G] {T : TitsSystem G} {U : Subgroup G}

namespace HasUnipotentComplement

/-- Right torus translation on the coset space $G / U$, sending $x U \mapsto x t U$ for $t \in T$.
Well-defined because $t \in T \le B$ normalizes $U$. -/
def torusRightTrans (hU : HasUnipotentComplement T U) (t : torusSubgroup T) : G ⧸ U → G ⧸ U :=
  Quotient.map' (fun x : G ↦ x * (t : G)) fun x y hxy ↦ by
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    have htB : (t : G)⁻¹ ∈ T.subgroupB := inv_mem (torusSubgroup_le_subgroupB T t.2)
    exact (by group : (t : G)⁻¹ * (x⁻¹ * y) * ((t : G)⁻¹)⁻¹ = (x * (t : G))⁻¹ * (y * (t : G))) ▸
      hU.conj_mem htB hxy

/-- Right torus translation by $t \in T$ maps the coset $x U$ to $(x t) U$. -/
@[simp]
theorem torusRightTrans_mk (hU : HasUnipotentComplement T U) (t : torusSubgroup T) (x : G) :
    hU.torusRightTrans t (QuotientGroup.mk x) = QuotientGroup.mk (x * (t : G)) := (rfl)

/-- Right torus translation by $1 \in T$ is the identity on $G / U$. -/
@[simp]
theorem torusRightTrans_one (hU : HasUnipotentComplement T U) (q : G ⧸ U) :
    hU.torusRightTrans 1 q = q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [hU.torusRightTrans_mk, OneMemClass.coe_one, mul_one]

/-- Right torus translation on $G / U$ satisfies $(q \cdot t_1) \cdot t_2 = q \cdot (t_1 t_2)$. -/
theorem torusRightTrans_mul (hU : HasUnipotentComplement T U) (t₁ t₂ : torusSubgroup T)
    (q : G ⧸ U) :
    hU.torusRightTrans (t₁ * t₂) q = hU.torusRightTrans t₂ (hU.torusRightTrans t₁ q) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [hU.torusRightTrans_mk, hU.torusRightTrans_mk, hU.torusRightTrans_mk, Subgroup.coe_mul,
    mul_assoc]

/-- Left $G$-translation on $G / U$ commutes with right torus translation `torusRightTrans`. -/
@[simp]
theorem smul_torusRightTrans (hU : HasUnipotentComplement T U) (t : torusSubgroup T) (g : G)
    (q : G ⧸ U) : g • hU.torusRightTrans t q = hU.torusRightTrans t (g • q) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [hU.torusRightTrans_mk, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk,
    hU.torusRightTrans_mk, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **Zero-dimensional Deligne–Lusztig character** $R_T^G(\theta) : G \to k$ associated to a
torus character $\theta : T \to k^\times$ and a Borel unipotent complement $U$ in a finite group $G$
over a commutative ring $k$ in which $\lvert T \rvert$ is invertible:
$R_T^G(\theta)(g) = (\lvert T \rvert : k)^{-1} \sum_{t \in T} \theta(t^{-1})
\#\{q \in G / U : g \cdot (q \cdot t) = q\}$. -/
noncomputable def deligneLusztigZero [Finite G] {k : Type*} [CommRing k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) (g : G) : k :=
  let _ : Fintype (torusSubgroup T) := Fintype.ofFinite (torusSubgroup T)
  (↑hH.unit⁻¹ : k) * ∑ t : torusSubgroup T,
    ((θ t⁻¹ : kˣ) : k) * (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k)

/-- Definitional equality for `PaperLib.TitsSystem.HasUnipotentComplement.deligneLusztigZero`. -/
lemma deligneLusztigZero_def [Finite G] {k : Type*} [CommRing k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) (g : G) :
    hU.deligneLusztigZero hH θ g =
      let _ : Fintype (torusSubgroup T) := Fintype.ofFinite (torusSubgroup T)
      (↑hH.unit⁻¹ : k) * ∑ t : torusSubgroup T,
        ((θ t⁻¹ : kˣ) : k) * (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k) := (rfl)

/-- Over a field $k$, the normalizing factor in `deligneLusztigZero` equals
$(\lvert T \rvert : k)^{-1}$. -/
@[simp]
theorem deligneLusztigZero_apply_field [Finite G] {k : Type*} [Field k]
    [Fintype (torusSubgroup T)] (hU : HasUnipotentComplement T U)
    (hH : IsUnit (Nat.card (torusSubgroup T) : k)) (θ : torusSubgroup T →* kˣ) (g : G) :
    hU.deligneLusztigZero hH θ g = (Nat.card (torusSubgroup T) : k)⁻¹ * ∑ t : torusSubgroup T,
      ((θ t⁻¹ : kˣ) : k) * (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k) := by
  rw [hU.deligneLusztigZero_def]
  have hinst : Fintype.ofFinite (torusSubgroup T) = ‹_› := Subsingleton.elim _ _
  dsimp only
  rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, hinst]

private theorem fixed_torusRightTrans_mk_iff (hU : HasUnipotentComplement T U) (g y : G)
    (t : torusSubgroup T) :
    g • hU.torusRightTrans t (QuotientGroup.mk y) = QuotientGroup.mk y ↔
      ∃ h : y⁻¹ * g * y ∈ T.subgroupB, hU.torusProj ⟨y⁻¹ * g * y, h⟩ = t⁻¹ := by
  rw [hU.torusRightTrans_mk, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
  have hrel : (g * (y * (t : G)))⁻¹ * y = ((y⁻¹ * g * y) * (t : G))⁻¹ := by group
  rw [hrel, inv_mem_iff]
  constructor
  · intro hmem
    have hyB : y⁻¹ * g * y ∈ T.subgroupB := by
      have hprod : ((y⁻¹ * g * y) * (t : G)) * (t : G)⁻¹ ∈ T.subgroupB :=
        mul_mem (hU.le_subgroupB hmem) (inv_mem (torusSubgroup_le_subgroupB T t.2))
      rwa [mul_inv_cancel_right] at hprod
    refine ⟨hyB, ?_⟩
    let b : T.subgroupB := ⟨y⁻¹ * g * y, hyB⟩
    let tB : T.subgroupB := ⟨t, (mem_torusSubgroup_iff.mp t.2).1⟩
    have hproj1 : hU.torusProj (b * tB) = 1 := hU.torusProj_eq_one_iff.mpr hmem
    rw [map_mul, hU.torusProj_torus] at hproj1
    exact eq_inv_of_mul_eq_one_left hproj1
  · rintro ⟨hyB, hproj⟩
    let b : T.subgroupB := ⟨y⁻¹ * g * y, hyB⟩
    let tB : T.subgroupB := ⟨t, (mem_torusSubgroup_iff.mp t.2).1⟩
    have hmul : hU.torusProj (b * tB) = 1 := by
      rw [map_mul, hU.torusProj_torus, hproj, inv_mul_cancel]
    exact hU.torusProj_eq_one_iff.mp hmul

private noncomputable def quotUEquivProdTorus (hU : HasUnipotentComplement T U) :
    G ⧸ U ≃ (G ⧸ T.subgroupB) × torusSubgroup T :=
  (Subgroup.quotientEquivProdOfLE hU.le_subgroupB).trans <|
    Equiv.prodCongr (Equiv.refl _)
      (let _ := hU.normal_subgroupOf; hU.quotientUMulEquivTorus.toEquiv)

private theorem quotUEquivProdTorus_symm_apply (hU : HasUnipotentComplement T U)
    (p : (G ⧸ T.subgroupB) × torusSubgroup T) :
    (quotUEquivProdTorus hU).symm p = QuotientGroup.mk (p.1.out * (p.2 : G)) := by
  let _ := hU.normal_subgroupOf
  change (Subgroup.quotientEquivProdOfLE hU.le_subgroupB).symm
    (p.1, hU.quotientUMulEquivTorus.symm p.2) = _
  rw [hU.quotientUMulEquivTorus_symm_apply]
  rfl

/-- **Harish-Chandra identification**: for any Borel unipotent complement $U$ to $T = B \cap N$ in a
finite group $G$ and any commutative ring $k$ in which $\lvert T \rvert$ is invertible, the
zero-dimensional Deligne–Lusztig function $R_T^G(\theta)$ coincides with the induced class function
$\mathrm{Ind}_B^G(\tilde{\theta})$ of the Borel-inflated character $\tilde{\theta} = \theta \circ
\pi$, requiring no invertibility of $\lvert U \rvert$ in $k$. -/
theorem deligneLusztigZero_eq_indClassFun [Finite G] {k : Type*} [CommRing k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) :
    hU.deligneLusztigZero hH θ =
      Subgroup.indClassFun T.subgroupB (fun b ↦ ((hU.inflateLinearChar θ b : kˣ) : k)) := by
  classical
  let _ : Fintype (torusSubgroup T) := Fintype.ofFinite (torusSubgroup T)
  let _ : Fintype (G ⧸ U) := Fintype.ofFinite (G ⧸ U)
  let _ : Fintype (G ⧸ T.subgroupB) := Fintype.ofFinite (G ⧸ T.subgroupB)
  let fB : T.subgroupB → k := fun b ↦ ((hU.inflateLinearChar θ b : kˣ) : k)
  have hfB_conj : ∀ y s : T.subgroupB, fB (s * y * s⁻¹) = fB y :=
    ClassFunction.mem_iff.mp ((hU.inflateLinearChar θ).comp_mem_classFunction Units.val)
  funext g
  have hdef : hU.deligneLusztigZero hH θ g =
      (↑hH.unit⁻¹ : k) * ∑ t : torusSubgroup T,
        ((θ t⁻¹ : kˣ) : k) * (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k) :=
    hU.deligneLusztigZero_def hH θ g
  rw [hdef]
  have hcard_sum (t : torusSubgroup T) :
      (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k) =
        ∑ q : G ⧸ U, if g • hU.torusRightTrans t q = q then (1 : k) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  have hswap : (∑ t : torusSubgroup T,
      ((θ t⁻¹ : kˣ) : k) * (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k)) =
      ∑ q : G ⧸ U, Function.indTerm fB g q.out := by
    have h1 : (∑ t : torusSubgroup T,
        ((θ t⁻¹ : kˣ) : k) * (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k)) =
        ∑ q : G ⧸ U, ∑ t : torusSubgroup T,
          if g • hU.torusRightTrans t q = q then ((θ t⁻¹ : kˣ) : k) else 0 :=
      (Finset.sum_congr rfl fun t _ ↦ by
        rw [hcard_sum t, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp).trans Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq_iff (t : torusSubgroup T) : (g • hU.torusRightTrans t q = q) ↔
        ∃ h : q.out⁻¹ * g * q.out ∈ T.subgroupB, hU.torusProj ⟨q.out⁻¹ * g * q.out, h⟩ = t⁻¹ := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact fixed_torusRightTrans_mk_iff hU g q.out t
    rw [Function.indTerm_apply]
    by_cases hyB : q.out⁻¹ * g * q.out ∈ T.subgroupB
    · rw [dite_eq_left hyB]
      let t₀ : torusSubgroup T := (hU.torusProj ⟨q.out⁻¹ * g * q.out, hyB⟩)⁻¹
      have hiff (t : torusSubgroup T) : (g • hU.torusRightTrans t q = q) ↔ t = t₀ := by
        rw [hq_iff t]
        simp only [hyB, exists_true_left, t₀]
        exact ⟨fun h ↦ inv_injective (by simpa only [inv_inv] using h.symm), fun h ↦ by simp [h]⟩
      have hsum_t : (∑ t : torusSubgroup T,
          if g • hU.torusRightTrans t q = q then ((θ t⁻¹ : kˣ) : k) else 0) =
          ∑ t : torusSubgroup T, if t = t₀ then ((θ t⁻¹ : kˣ) : k) else 0 :=
        Finset.sum_congr rfl fun t _ ↦ ite_congr (propext (hiff t)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [hsum_t, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ t₀)).elim]
      simp only [t₀, inv_inv, fB, hU.inflateLinearChar_apply]
    · rw [dite_eq_right hyB]
      exact Finset.sum_eq_zero fun t _ ↦
        ite_eq_right_iff.mpr fun hfix ↦ (hyB ((hq_iff t).mp hfix).1).elim
  rw [hswap]
  let e := (quotUEquivProdTorus hU).symm
  have he_sum :
      (∑ q : G ⧸ U, Function.indTerm fB g q.out) =
        (Nat.card (torusSubgroup T) : k) * Subgroup.indClassFun T.subgroupB fB g := by
    rw [← e.sum_comp (fun q : G ⧸ U ↦ Function.indTerm fB g q.out), Fintype.sum_prod_type]
    have hinner (x : G ⧸ T.subgroupB) (s : torusSubgroup T) :
        Function.indTerm fB g (e (x, s)).out = Function.indTerm fB g x.out := by
      refine Function.indTerm_eq_of_mk_eq_of_conj fB hfB_conj g _ _ ?_
      have hout_U : (QuotientGroup.mk (e (x, s)).out : G ⧸ U) =
          QuotientGroup.mk (x.out * (s : G)) :=
        (QuotientGroup.out_eq' (e (x, s))).trans (quotUEquivProdTorus_symm_apply hU (x, s))
      have hrelU : (e (x, s)).out⁻¹ * (x.out * (s : G)) ∈ U :=
        QuotientGroup.leftRel_apply.mp (Quotient.exact' hout_U)
      apply QuotientGroup.eq.mpr
      have hprod : ((e (x, s)).out⁻¹ * (x.out * (s : G))) * (s : G)⁻¹ ∈ T.subgroupB :=
        mul_mem (hU.le_subgroupB hrelU) (inv_mem (torusSubgroup_le_subgroupB T s.2))
      exact (by group : ((e (x, s)).out⁻¹ * (x.out * (s : G))) * (s : G)⁻¹ =
        (e (x, s)).out⁻¹ * x.out) ▸ hprod
    calc
      (∑ x : G ⧸ T.subgroupB, ∑ s : torusSubgroup T, Function.indTerm fB g (e (x, s)).out)
          = ∑ x : G ⧸ T.subgroupB, ∑ _s : torusSubgroup T, Function.indTerm fB g x.out :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ hinner x s
      _ = ∑ x : G ⧸ T.subgroupB,
            (Nat.card (torusSubgroup T) : k) * Function.indTerm fB g x.out := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
      _ = (Nat.card (torusSubgroup T) : k) * Subgroup.indClassFun T.subgroupB fB g := by
        rw [← Finset.mul_sum, Subgroup.indClassFun_apply]
        exact congrArg ((Nat.card (torusSubgroup T) : k) * ·)
          (Finset.sum_congr rfl fun q _ ↦ Function.indTerm_apply fB g q.out)
  rw [he_sum, ← mul_assoc]
  have hunit_mul : (↑hH.unit⁻¹ : k) * (Nat.card (torusSubgroup T) : k) = 1 :=
    (congrArg ((↑hH.unit⁻¹ : k) * ·) hH.unit_spec.symm).trans hH.val_inv_mul
  rw [hunit_mul, one_mul]

/-- The zero-dimensional Deligne–Lusztig function $R_T^G(\theta)$ is conjugation-invariant, hence
belongs to `ClassFunction k G`. -/
theorem deligneLusztigZero_mem_classFunction [Finite G] {k : Type*} [CommRing k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) :
    hU.deligneLusztigZero hH θ ∈ ClassFunction k G := by
  rw [hU.deligneLusztigZero_eq_indClassFun hH θ]
  exact Subgroup.indClassFun_mem_classFunction T.subgroupB
    ((hU.inflateLinearChar θ).comp_mem_classFunction Units.val)

/-- The zero-dimensional Deligne–Lusztig character $R_T^G(\theta)$ bundled as an element of
`ClassFunction k G`. -/
noncomputable def deligneLusztigZeroClassFunction [Finite G] {k : Type*} [CommRing k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) : ClassFunction k G :=
  ⟨hU.deligneLusztigZero hH θ, hU.deligneLusztigZero_mem_classFunction hH θ⟩

/-- Evaluating `deligneLusztigZeroClassFunction` at $g \in G$ recovers `deligneLusztigZero`. -/
@[simp]
theorem deligneLusztigZeroClassFunction_apply [Finite G] {k : Type*} [CommRing k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) (g : G) :
    (hU.deligneLusztigZeroClassFunction hH θ).1 g = hU.deligneLusztigZero hH θ g := (rfl)

/-- Over any field $k$ in which $\lvert T \rvert$ is invertible, the zero-dimensional
Deligne–Lusztig function $R_T^G(\theta)$ equals the trace character of the Harish-Chandra
principal-series representation $I_B^G(\theta)$. -/
theorem deligneLusztigZero_eq_character_principalSeriesFDRep [Finite G] {k : Type*} [Field k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) :
    hU.deligneLusztigZero hH θ = (hU.principalSeriesFDRep θ).character := by
  rw [hU.deligneLusztigZero_eq_indClassFun hH θ, hU.principalSeriesFDRep_def,
    ← Subgroup.indClassFun_ofFDRep_character]
  exact congrArg _ (funext fun b ↦ (FDRep.char_ofLinearCharacter (hU.inflateLinearChar θ) b).symm)

/-- Over any field $k$ in which $\lvert T \rvert$ is invertible, the bundled zero-dimensional
Deligne–Lusztig class function equals `ClassFunction.ofFDRep (hU.principalSeriesFDRep θ)`. -/
@[simp]
theorem deligneLusztigZeroClassFunction_eq_ofFDRep [Finite G] {k : Type*} [Field k]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k))
    (θ : torusSubgroup T →* kˣ) :
    hU.deligneLusztigZeroClassFunction hH θ =
      ClassFunction.ofFDRep (hU.principalSeriesFDRep θ) := by
  ext g
  rw [hU.deligneLusztigZeroClassFunction_apply, ClassFunction.ofFDRep_apply,
    hU.deligneLusztigZero_eq_character_principalSeriesFDRep hH θ]

/-- **Torus-dual completeness** (function form): for any Borel unipotent complement $U$ to an
abelian torus $T = B \cap N$ in a finite group $G$ over a field $k$ in which $\lvert T \rvert$ is
invertible and which has enough roots of unity of order $\exp(T)$, summing $R_T^G(\theta)$ over all
torus characters $\theta \in \mathrm{Hom}(T, k^\times)$ recovers $\mathrm{Ind}_U^G(1)$. -/
theorem sum_deligneLusztigZero [Finite G] [IsMulCommutative (torusSubgroup T)] {k : Type*} [Field k]
    [HasEnoughRootsOfUnity k (Monoid.exponent (torusSubgroup T))] (hU : HasUnipotentComplement T U)
    (hH : IsUnit (Nat.card (torusSubgroup T) : k)) :
    ∑ θ : torusSubgroup T →* kˣ, hU.deligneLusztigZero hH θ = Subgroup.indClassFun U 1 := by
  classical
  let _ : Fintype (torusSubgroup T) := Fintype.ofFinite (torusSubgroup T)
  let _ : Fintype (G ⧸ U) := Fintype.ofFinite (G ⧸ U)
  let _ : CommGroup (torusSubgroup T) :=
    { (inferInstance : Group (torusSubgroup T)) with mul_comm := IsMulCommutative.is_comm.comm }
  funext g
  rw [Finset.sum_apply]
  simp_rw [hU.deligneLusztigZero_apply_field hH, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have horth (t : torusSubgroup T) : (∑ θ : torusSubgroup T →* kˣ,
      ((θ t⁻¹ : kˣ) : k) * (Nat.card {q : G ⧸ U // g • hU.torusRightTrans t q = q} : k)) =
      if t = 1 then (Nat.card (torusSubgroup T) : k) * (Nat.card {q : G ⧸ U // g • q = q} : k)
      else 0 := by
    rw [← Finset.sum_mul, show (∑ θ : torusSubgroup T →* kˣ, ((θ t⁻¹ : kˣ) : k)) =
        if t = 1 then (Nat.card (torusSubgroup T) : k) else 0 by
      simpa only [inv_eq_one] using CommGroup.sum_monoidHom_apply_eq_ite (M := k) t⁻¹]
    split_ifs with ht
    · subst ht; simp only [hU.torusRightTrans_one]
    · rw [zero_mul]
  simp_rw [horth]
  rw [Finset.sum_ite_eq' Finset.univ (1 : torusSubgroup T),
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ _)).elim,
    ← mul_assoc, inv_mul_cancel₀ hH.ne_zero, one_mul]
  have hcard_fix : (Nat.card {q : G ⧸ U // g • q = q} : k) =
      ∑ q : G ⧸ U, if g • q = q then (1 : k) else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rw [hcard_fix, Subgroup.indClassFun_apply]
  exact Finset.sum_congr rfl fun q _ ↦ by
    have hfix : g • q = q ↔ q.out⁻¹ * g * q.out ∈ U := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact smul_quotientGroup_mk_eq_self_iff U g q.out
    by_cases hq : g • q = q
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim, dite_eq_left (hfix.mp hq), Pi.one_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim, dite_eq_right (mt hfix.mpr hq)]

/-- **Torus-dual completeness** (bundled `ClassFunction` form): for any Borel unipotent complement
$U$ to an abelian torus $T = B \cap N$ in a finite group $G$,
$\sum_{\theta \in \mathrm{Hom}(T, k^\times)} R_T^G(\theta) = \mathrm{Ind}_U^G(\mathbf{1}_U)$ in
`ClassFunction k G`. -/
theorem sum_deligneLusztigZeroClassFunction [Finite G] [IsMulCommutative (torusSubgroup T)]
    {k : Type*} [Field k] [HasEnoughRootsOfUnity k (Monoid.exponent (torusSubgroup T))]
    (hU : HasUnipotentComplement T U) (hH : IsUnit (Nat.card (torusSubgroup T) : k)) :
    ∑ θ : torusSubgroup T →* kˣ, hU.deligneLusztigZeroClassFunction hH θ =
      Subgroup.indClassFunction U ⟨1, ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩ := by
  ext g
  rw [Submodule.coe_sum, Finset.sum_apply, Subgroup.indClassFunction_apply]
  change (∑ θ : torusSubgroup T →* kˣ, hU.deligneLusztigZero hH θ g) =
    Subgroup.indClassFun U (1 : U → k) g
  rw [← Finset.sum_apply, hU.sum_deligneLusztigZero hH]

end HasUnipotentComplement

end DeligneLusztigAndHarishChandra

section MackeyBruhat

universe u

private theorem finrank_end_of_finrank_eq_one {k : Type u} [Field k] {S : Type*} [Monoid S]
    (X : FDRep k S) (hX : Module.finrank k X = 1) :
    Module.finrank k (X ⟶ X) = 1 := by
  have : Nontrivial X := Module.nontrivial_of_finrank_eq_succ hX
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hspan : (k ∙ v) = (⊤ : Submodule k X) := (finrank_eq_one_iff_of_ne_zero v hv).mp hX
  let φ : (X ⟶ X) →ₗ[k] X :=
    { toFun := fun f ↦ f.hom.hom.hom v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hφ : Function.Injective φ := fun f g hfg ↦ Action.Hom.ext <| FGModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : x ∈ _)
      exact (map_smul f.hom.hom.hom c v).trans
        (congrArg (c • ·) hfg |>.trans (map_smul g.hom.hom.hom c v).symm)
  have hle : Module.finrank k (X ⟶ X) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective hφ).trans hX.le
  have hpos : 0 < Module.finrank k (X ⟶ X) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨𝟙 X, fun h0 ↦ hv (congrArg φ h0)⟩
  omega

private theorem finrank_hom_ofLinearCharacter {k : Type u} [Field k] {S : Type*} [Monoid S]
    [DecidableEq (S →* kˣ)] (χ ψ : S →* kˣ) :
    Module.finrank k (FDRep.ofLinearCharacter χ ⟶ FDRep.ofLinearCharacter ψ) =
      if χ = ψ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact finrank_end_of_finrank_eq_one _ (FDRep.finrank_ofLinearCharacter χ)
  · exact CategoryTheory.finrank_hom_simple_simple_eq_zero_of_not_iso k
      fun e ↦ h ((FDRep.nonempty_iso_ofLinearCharacter_iff χ ψ).mp ⟨e⟩)

namespace IsSplit

variable {k G : Type u} [Field k] [Group G] {T : TitsSystem G} {p : ℕ} {U : Subgroup G}

private theorem mackey_linearChar_eq_iff (hS : IsSplit T p U) (n : T.subgroupN)
    (θ θ' : torusSubgroup T →* kˣ) :
    (hS.hasUnipotentComplement.inflateLinearChar θ).comp
        ((mackeySubgroup (n : G) T.subgroupB T.subgroupB).subgroupOf T.subgroupB).subtype =
      (hS.hasUnipotentComplement.inflateLinearChar θ').comp
        (mackeyToH (n : G) T.subgroupB T.subgroupB) ↔
      (QuotientGroup.mk n : T.WeylGroup)⁻¹ • θ = θ' := by
  let hU := hS.hasUnipotentComplement
  let Bn := (mackeySubgroup (n : G) T.subgroupB T.subgroupB).subgroupOf T.subgroupB
  let inc : Bn →* G := T.subgroupB.subtype.comp Bn.subtype
  have hinc : Function.Injective inc := T.subgroupB.subtype_injective.comp Bn.subtype_injective
  have hconj_iff (x : G) :
      x ∈ MulAut.conj (n : G) • T.subgroupB ↔ (n : G)⁻¹ * x * (n : G) ∈ T.subgroupB := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv]
  have hrange : inc.range = T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB) := by
    ext g
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ Subgroup.mem_inf.mpr ?_, fun hg ↦ ?_⟩
    · have hxM := mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp x.2)
      exact ⟨hxM.1, (hconj_iff _).mpr hxM.2⟩
    · rcases Subgroup.mem_inf.mp hg with ⟨hgB, hgConj⟩
      exact ⟨⟨⟨g, hgB⟩, Subgroup.mem_subgroupOf.mpr
        (mem_mackeySubgroup_iff.mpr ⟨hgB, (hconj_iff g).mp hgConj⟩)⟩, rfl⟩
  have hH_mackey (t : torusSubgroup T) :
      (t : G) ∈ mackeySubgroup (n : G) T.subgroupB T.subgroupB :=
    mem_mackeySubgroup_iff.mpr ⟨(mem_torusSubgroup_iff.mp t.2).1,
      (mem_torusSubgroup_iff.mp (inv_conj_mem_torusSubgroup n t.2)).1⟩
  rw [show ((QuotientGroup.mk n : T.WeylGroup)⁻¹ • θ = θ') ↔
      θ = (QuotientGroup.mk n : T.WeylGroup) • θ' from
    ⟨fun h ↦ by rw [← h, smul_inv_smul], fun h ↦ by rw [h, inv_smul_smul]⟩]
  constructor
  · intro h
    ext t
    let xB : Bn := ⟨⟨t, (mem_torusSubgroup_iff.mp t.2).1⟩, hH_mackey t⟩
    have hx := DFunLike.congr_fun h xB
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype] at hx
    have hx_lhs : hU.inflateLinearChar θ xB.1 = θ t := hU.inflateLinearChar_torus θ t
    have hm : (mackeyToH (n : G) T.subgroupB T.subgroupB xB : T.subgroupB) =
        ⟨(n : G)⁻¹ * (t : G) * (n : G),
          (mem_torusSubgroup_iff.mp (inv_conj_mem_torusSubgroup n t.2)).1⟩ :=
      Subtype.ext (coe_mackeyToH_apply (n : G) T.subgroupB T.subgroupB xB)
    let t' : torusSubgroup T :=
      ⟨(n : G)⁻¹ * (t : G) * (n : G), inv_conj_mem_torusSubgroup n t.2⟩
    rw [hx_lhs, hm, hU.inflateLinearChar_apply, hU.torusProj_torus t'] at hx
    exact congrArg Units.val hx
  · intro hθ
    let E : Subgroup Bn :=
      MonoidHom.eqLocus ((hU.inflateLinearChar θ).comp Bn.subtype)
        ((hU.inflateLinearChar θ').comp (mackeyToH (n : G) T.subgroupB T.subgroupB))
    have hTE : torusSubgroup T ≤ E.map inc := fun g hg ↦ by
      let t : torusSubgroup T := ⟨g, hg⟩
      let xB : Bn := ⟨⟨g, (mem_torusSubgroup_iff.mp hg).1⟩, hH_mackey t⟩
      refine ⟨xB, show hU.inflateLinearChar θ xB.1 =
        hU.inflateLinearChar θ' (mackeyToH (n : G) T.subgroupB T.subgroupB xB) from ?_, rfl⟩
      have hm : (mackeyToH (n : G) T.subgroupB T.subgroupB xB : T.subgroupB) =
          ⟨(n : G)⁻¹ * g * (n : G),
            (mem_torusSubgroup_iff.mp (inv_conj_mem_torusSubgroup n hg)).1⟩ :=
        Subtype.ext (coe_mackeyToH_apply (n : G) T.subgroupB T.subgroupB xB)
      rw [hU.inflateLinearChar_torus θ t, hm, hU.inflateLinearChar_apply,
        hU.torusProj_torus ⟨(n : G)⁻¹ * g * (n : G), inv_conj_mem_torusSubgroup n hg⟩]
      exact DFunLike.congr_fun hθ t
    have hUE : U ⊓ (MulAut.conj (n : G) • U) ≤ E.map inc := fun u hu ↦ by
      rcases Subgroup.mem_inf.mp hu with ⟨huU, huConj⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv] at huConj
      let uB : Bn := ⟨⟨u, hS.le_subgroupB huU⟩,
        mem_mackeySubgroup_iff.mpr ⟨hS.le_subgroupB huU, hS.le_subgroupB huConj⟩⟩
      refine ⟨uB, show hU.inflateLinearChar θ uB.1 =
        hU.inflateLinearChar θ' (mackeyToH (n : G) T.subgroupB T.subgroupB uB) from ?_, rfl⟩
      have hmU : ((mackeyToH (n : G) T.subgroupB T.subgroupB uB : T.subgroupB) : G) ∈ U :=
        (coe_mackeyToH_apply (n : G) T.subgroupB T.subgroupB uB).symm ▸ huConj
      rw [hU.inflateLinearChar_of_mem_u θ huU, hU.inflateLinearChar_of_mem_u θ' hmU]
    have hmap_eq : E.map inc = inc.range :=
      le_antisymm (Subgroup.map_le_range inc E) <| by
        rw [hrange, hS.subgroupB_inf_conj_subgroupB_eq n]
        exact sup_le hTE hUE
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨y, hyE, hyx⟩ : inc x ∈ E.map inc := hmap_eq.symm ▸ ⟨x, rfl⟩
    exact hinc hyx ▸ hyE

/-- **Mackey–Bruhat intertwining dimension formula**: over any field $k$ and finite group $G$ with
a split $(B, N)$-pair, the dimension of the intertwining space
$\mathrm{Hom}_{k[G]}(I_B^G(\theta), I_B^G(\theta'))$ equals
$\#\{w \in W : {}^w \theta = \theta'\}$. -/
theorem finrank_hom_principalSeriesFDRep [Finite G] (hS : IsSplit T p U)
    (θ θ' : torusSubgroup T →* kˣ) :
    Module.finrank k
        (hS.hasUnipotentComplement.principalSeriesFDRep θ ⟶
          hS.hasUnipotentComplement.principalSeriesFDRep θ') =
      Nat.card {w : T.WeylGroup // w • θ = θ'} := by
  classical
  let _ : Fintype T.WeylGroup := Fintype.ofFinite T.WeylGroup
  let _ : Fintype (DoubleCoset.Quotient (T.subgroupB : Set G) T.subgroupB) := Fintype.ofFinite _
  let A : FDRep k T.subgroupB :=
    FDRep.ofLinearCharacter (hS.hasUnipotentComplement.inflateLinearChar θ)
  let B : FDRep k T.subgroupB :=
    FDRep.ofLinearCharacter (hS.hasUnipotentComplement.inflateLinearChar θ')
  rw [hS.hasUnipotentComplement.principalSeriesFDRep_def,
    hS.hasUnipotentComplement.principalSeriesFDRep_def, finrank_hom_indFDRep_mackey A B]
  have hsum_weyl :
      (∑ D : DoubleCoset.Quotient (T.subgroupB : Set G) T.subgroupB,
          Module.finrank k
            (Subgroup.resFDRep
                ((mackeySubgroup D.out T.subgroupB T.subgroupB).subgroupOf T.subgroupB) A ⟶
              (Action.res (FGModuleCat k) (mackeyToH D.out T.subgroupB T.subgroupB)).obj B)) =
        ∑ w : T.WeylGroup, if w⁻¹ • θ = θ' then 1 else 0 := by
    rw [← (bruhatDoubleCosetEquiv T).sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    have hout_eq : DoubleCoset.mk T.subgroupB T.subgroupB
        (bruhatDoubleCosetEquiv T (QuotientGroup.mk n)).out =
        DoubleCoset.mk T.subgroupB T.subgroupB (n : G) :=
      (DoubleCoset.out_eq' _).trans (bruhatDoubleCosetEquiv_mk T n)
    obtain ⟨b₁, hb₁, b₂, hb₂, hrep⟩ := DoubleCoset.eq.mp hout_eq.symm
    rw [hrep, finrank_hom_res_mackeyToH_mul_left_mul_right A B hb₁ hb₂ (n : G)]
    change Module.finrank k
      ((Action.res (FGModuleCat k)
          ((mackeySubgroup (n : G) T.subgroupB T.subgroupB).subgroupOf T.subgroupB).subtype).obj
          (FDRep.ofLinearCharacter (hS.hasUnipotentComplement.inflateLinearChar θ)) ⟶
        (Action.res (FGModuleCat k) (mackeyToH (n : G) T.subgroupB T.subgroupB)).obj
          (FDRep.ofLinearCharacter (hS.hasUnipotentComplement.inflateLinearChar θ'))) = _
    rw [FDRep.actionRes_obj_ofLinearCharacter, FDRep.actionRes_obj_ofLinearCharacter,
      finrank_hom_ofLinearCharacter]
    exact ite_congr (propext (hS.mackey_linearChar_eq_iff n θ θ')) (fun _ ↦ rfl) (fun _ ↦ rfl)
  convert hsum_weyl.trans ?_
  calc
    (∑ w : T.WeylGroup, if w⁻¹ • θ = θ' then 1 else 0)
        = ∑ w : T.WeylGroup, if w • θ = θ' then 1 else 0 :=
      Equiv.sum_comp (Equiv.inv T.WeylGroup) (fun w ↦ if w • θ = θ' then 1 else 0)
    _ = Nat.card {w : T.WeylGroup // w • θ = θ'} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

/-- Specializing `finrank_hom_principalSeriesFDRep` to $\theta' = \theta$ identifies the
endomorphism dimension of $I_B^G(\theta)$ with the order of the Weyl stabilizer
$\mathrm{Stab}_W(\theta)$. -/
theorem finrank_end_principalSeriesFDRep [Finite G] (hS : IsSplit T p U)
    (θ : torusSubgroup T →* kˣ) :
    Module.finrank k
        (hS.hasUnipotentComplement.principalSeriesFDRep θ ⟶
          hS.hasUnipotentComplement.principalSeriesFDRep θ) =
      Nat.card (MulAction.stabilizer T.WeylGroup θ) :=
  hS.finrank_hom_principalSeriesFDRep θ θ

/-- **Mackey–Bruhat inner product formula**: over any field $k$ in which $\lvert G \rvert$ is
invertible, the class-function pairing of two zero-dimensional Deligne–Lusztig characters in a
split $(B, N)$-pair satisfies $\langle R_T^G(\theta), R_T^G(\theta') \rangle_G =
(\#\{w \in W : {}^w \theta = \theta'\} : k)$. -/
theorem characterPairing_deligneLusztigZero [Fintype G] (hS : IsSplit T p U)
    (hG : IsUnit (Nat.card G : k)) (θ θ' : torusSubgroup T →* kˣ) :
    ClassFunction.characterPairing
        (hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
          (isUnit_natCard_subgroup (torusSubgroup T) hG) θ)
        (hS.hasUnipotentComplement.deligneLusztigZeroClassFunction
          (isUnit_natCard_subgroup (torusSubgroup T) hG) θ') =
      (Nat.card {w : T.WeylGroup // w • θ = θ'} : k) := by
  let _ : Invertible (Nat.card G : k) := hG.invertible
  rw [hS.hasUnipotentComplement.deligneLusztigZeroClassFunction_eq_ofFDRep,
    hS.hasUnipotentComplement.deligneLusztigZeroClassFunction_eq_ofFDRep,
    ClassFunction.characterPairing_symm, ClassFunction.characterPairing_ofFDRep_eq_finrank,
    hS.finrank_hom_principalSeriesFDRep θ θ']

/-- **Principal-series irreducibility criterion** (categorical `Simple` form): in a finite group
$G$ with a split $(B, N)$-pair over an algebraically closed field $k$ in which $\lvert G \rvert$ is
invertible, $I_B^G(\theta)$ is simple if and only if its Weyl stabilizer $\mathrm{Stab}_W(\theta)$
is trivial. -/
theorem simple_principalSeriesFDRep_iff [Finite G] [IsAlgClosed k] (hS : IsSplit T p U)
    (hG : IsUnit (Nat.card G : k)) (θ : torusSubgroup T →* kˣ) :
    Simple (hS.hasUnipotentComplement.principalSeriesFDRep θ) ↔
      MulAction.stabilizer T.WeylGroup θ = ⊥ := by
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  rw [FDRep.simple_iff_end_is_rank_one, hS.finrank_end_principalSeriesFDRep θ,
    Nat.card_eq_one_iff_unique]
  refine ⟨fun ⟨hsub, _⟩ ↦ eq_bot_iff.mpr fun w hw ↦ ?_, fun hbot ↦ ?_⟩
  · exact Subgroup.mem_bot.mpr
      (congrArg Subtype.val (hsub.elim (⟨w, hw⟩ : MulAction.stabilizer T.WeylGroup θ) 1))
  · exact hbot ▸ ⟨inferInstance, ⟨1⟩⟩

/-- **Principal-series irreducibility criterion** (`Representation.IsIrreducible` form): in a
finite group $G$ with a split $(B, N)$-pair over an algebraically closed field $k$ in which
$\lvert G \rvert$ is invertible, $I_B^G(\theta)$ is irreducible (of degree $[G : B]$ by
`finrank_principalSeriesFDRep`) if and only if $\mathrm{Stab}_W(\theta) = \bot$. -/
theorem isIrreducible_principalSeriesFDRep_iff [Finite G] [IsAlgClosed k] (hS : IsSplit T p U)
    (hG : IsUnit (Nat.card G : k)) (θ : torusSubgroup T →* kˣ) :
    Representation.IsIrreducible (hS.hasUnipotentComplement.principalSeriesFDRep θ).ρ ↔
      MulAction.stabilizer T.WeylGroup θ = ⊥ := by
  rw [← FDRep.simple_iff_isIrreducible, hS.simple_principalSeriesFDRep_iff hG θ]

end IsSplit

end MackeyBruhat

end TitsSystem

open Matrix

section GL2ZMod3Witnesses

private lemma zmod3_units_eq_one_or_neg_one (u : (ZMod 3)ˣ) : u = 1 ∨ u = -1 := by
  have hval := ZMod.val_lt (u : ZMod 3)
  have hne0 : (u : ZMod 3).val ≠ 0 :=
    fun h0 ↦ Units.ne_zero u ((ZMod.val_eq_zero (u : ZMod 3)).mp h0)
  rcases (by omega : (u : ZMod 3).val = 1 ∨ (u : ZMod 3).val = 2) with h1 | h2
  · exact Or.inl (Units.ext (ZMod.val_injective 3 (h1.trans (ZMod.val_one 3).symm)))
  · exact Or.inr (Units.ext (ZMod.val_injective 3 (h2.trans (ZMod.val_neg_one 2).symm)))

private lemma zmod3_neg_one_unit_ne_one : (-1 : (ZMod 3)ˣ) ≠ 1 := fun h ↦ by
  have hv : ((-1 : ZMod 3)).val = (1 : ZMod 3).val :=
    congrArg (fun x : (ZMod 3)ˣ ↦ (x : ZMod 3).val) h
  rw [ZMod.val_neg_one 2, ZMod.val_one 3] at hv; omega

/-- The nontrivial quadratic sign character $\mathrm{sgn} : (\mathbb{Z}/3\mathbb{Z})^\times \to
\mathbb{C}^\times$ sending $1 \mapsto 1$ and $-1 \mapsto -1$. -/
noncomputable def zmod3SignChar : (ZMod 3)ˣ →* ℂˣ where
  toFun u := if u = 1 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    rcases zmod3_units_eq_one_or_neg_one u with rfl | rfl <;>
      rcases zmod3_units_eq_one_or_neg_one v with rfl | rfl <;>
      simp [zmod3_neg_one_unit_ne_one]

/-- The sign character `zmod3SignChar` maps `1` to `1`. -/
@[simp]
theorem zmod3SignChar_one : zmod3SignChar 1 = 1 := map_one zmod3SignChar

/-- The sign character `zmod3SignChar` maps `-1` to `-1`. -/
@[simp]
theorem zmod3SignChar_neg_one : zmod3SignChar (-1) = -1 := by
  change (if (-1 : (ZMod 3)ˣ) = 1 then (1 : ℂˣ) else -1) = -1
  exact ite_eq_right_iff.mpr fun h ↦ (zmod3_neg_one_unit_ne_one h).elim

/-- The regular torus character $\theta_{\mathrm{reg}} : T_2(\mathbb{Z}/3\mathbb{Z}) \to
\mathbb{C}^\times$ sending $\mathrm{diag}(d_0, d_1) \mapsto \mathrm{sgn}(d_0)$. -/
noncomputable def gl2ZMod3RegularTorusChar :
    TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) →* ℂˣ :=
  zmod3SignChar.comp <| (Pi.evalMonoidHom (fun _ : Fin 2 ↦ (ZMod 3)ˣ) 0).comp <|
    UpperTriangularGroup.diag.comp
      (Subgroup.inclusion ((TitsSystem.torusSubgroup_le_subgroupB (glTitsSystem (ZMod 3) 1)).trans
        (glTitsSystem_subgroupB (ZMod 3) 1).le))

/-- Evaluation of `gl2ZMod3RegularTorusChar` on a diagonal matrix `diagGL d`. -/
@[simp]
theorem gl2ZMod3RegularTorusChar_diagGL (d : Fin 2 → (ZMod 3)ˣ)
    (hd : diagGL d ∈ TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1)) :
    gl2ZMod3RegularTorusChar ⟨diagGL d, hd⟩ = zmod3SignChar (d 0) := by
  have hb : (⟨diagGL d, ((TitsSystem.torusSubgroup_le_subgroupB (glTitsSystem (ZMod 3) 1)).trans
      (glTitsSystem_subgroupB (ZMod 3) 1).le) hd⟩ :
        upperTriangularGroup (Fin 2) (ZMod 3)) = UpperTriangularGroup.diagonalHom d :=
    Subtype.ext (UpperTriangularGroup.coe_diagonalHom d).symm
  change zmod3SignChar
    (UpperTriangularGroup.diag ⟨diagGL d,
      ((TitsSystem.torusSubgroup_le_subgroupB (glTitsSystem (ZMod 3) 1)).trans
        (glTitsSystem_subgroupB (ZMod 3) 1).le) hd⟩ 0) = zmod3SignChar (d 0)
  rw [hb, UpperTriangularGroup.diag_diagonalHom]

/-- The order $48$ of $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ is invertible in $\mathbb{C}$. -/
theorem isUnit_natCard_gl2_zmod3 : IsUnit (Nat.card (GL (Fin 2) (ZMod 3)) : ℂ) := by
  rw [natCard_GL_fin_two (ZMod 3), Nat.card_zmod]; norm_num

private lemma index_gl2_zmod3_subgroupB : (glTitsSystem (ZMod 3) 1).subgroupB.index = 4 := by
  rw [glTitsSystem_subgroupB]
  have h := GL2Borel.index_eq (F := ZMod 3)
  change (upperTriangularGroup (Fin 2) (ZMod 3)).index = Fintype.card (ZMod 3) + 1 at h
  rw [h, ZMod.card]

private lemma inv_permutationGL_mul_diagGL_mul_permutationGL {m : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin m)) (d : Fin m → Rˣ) :
    (permutationGL (k := R) σ)⁻¹ * diagGL d * permutationGL (k := R) σ = diagGL (d ∘ σ) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [coe_permutationGL_inv_mul_mul_permutationGL_apply, diagGL_apply, diagGL_apply]
    simp [σ.injective.eq_iff]

/-- The Weyl stabilizer of `gl2ZMod3RegularTorusChar` in the Weyl group of
$\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ is trivial. -/
theorem stabilizer_gl2ZMod3RegularTorusChar_eq_bot :
    MulAction.stabilizer (glTitsSystem (ZMod 3) 1).WeylGroup gl2ZMod3RegularTorusChar = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [MulAction.mem_stabilizer_iff] at hw
  let eW := glTitsSystemWeylGroupMulEquivPerm (ZMod 3) 1
  let σ : Equiv.Perm (Fin 2) := eW w
  let nσ : (glTitsSystem (ZMod 3) 1).subgroupN :=
    ⟨permutationGL (k := ZMod 3) σ,
      by simpa only [glTitsSystem_subgroupN] using permutationGL_mem_normalizer σ⟩
  rw [(eW.symm_apply_apply w).symm, glTitsSystemWeylGroupMulEquivPerm_symm_apply (ZMod 3) 1 σ] at hw
  let d : Fin 2 → (ZMod 3)ˣ := fun i ↦ if i = 0 then -1 else 1
  have hd_mem : diagGL d ∈ TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) :=
    (glTitsSystem_torusSubgroup (ZMod 3) 1).symm ▸ mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩
  have hdσ_mem : diagGL (d ∘ σ) ∈ TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) :=
    (glTitsSystem_torusSubgroup (ZMod 3) 1).symm ▸
      mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d ∘ σ, rfl⟩
  have ht₀ := DFunLike.congr_fun hw ⟨diagGL d, hd_mem⟩
  rw [TitsSystem.weylCharacterSMul_mk_apply] at ht₀
  have hsub :
      (⟨(nσ : GL (Fin 2) (ZMod 3))⁻¹ * diagGL d * (nσ : GL (Fin 2) (ZMod 3)),
        TitsSystem.inv_conj_mem_torusSubgroup nσ hd_mem⟩ :
          TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1)) = ⟨diagGL (d ∘ σ), hdσ_mem⟩ :=
    Subtype.ext (inv_permutationGL_mul_diagGL_mul_permutationGL σ d)
  rw [hsub, gl2ZMod3RegularTorusChar_diagGL, gl2ZMod3RegularTorusChar_diagGL] at ht₀
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 :=
    (by have := x.isLt; omega : x.val = 0 ∨ x.val = 1).imp Fin.ext Fin.ext
  have hσ0 : σ 0 = 0 := (hfin2 (σ 0)).resolve_right fun h01 ↦ by
    have hd_σ0 : (d ∘ σ) 0 = 1 := by simp [d, h01]
    have hd_0 : d 0 = -1 := by simp [d]
    rw [hd_σ0, hd_0, zmod3SignChar_one, zmod3SignChar_neg_one] at ht₀
    exact absurd (congrArg Units.val ht₀) (by norm_num)
  have hσ_eq_one : σ = 1 := Equiv.ext fun i ↦ by
    rcases hfin2 i with rfl | rfl
    · exact hσ0
    · exact (hfin2 (σ 1)).resolve_left fun h10 ↦
        absurd (congrArg Fin.val (σ.injective (h10.trans hσ0.symm))) (by decide)
  exact Subgroup.mem_bot.mpr (eW.injective (by simpa only [σ, map_one] using hσ_eq_one))

/-- **Irreducible principal-series witness**: the complex principal-series representation of
$\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ attached to `gl2ZMod3RegularTorusChar` is simple. -/
theorem simple_principalSeriesFDRep_gl2ZMod3RegularTorusChar :
    Simple ((hasUnipotentComplement_glTitsSystem (ZMod 3) 1).principalSeriesFDRep
      gl2ZMod3RegularTorusChar) :=
  (isSplit_glTitsSystem_zmod3.simple_principalSeriesFDRep_iff isUnit_natCard_gl2_zmod3
    gl2ZMod3RegularTorusChar).mpr stabilizer_gl2ZMod3RegularTorusChar_eq_bot

/-- The regular principal-series representation of $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ has
complex dimension $4$. -/
theorem finrank_principalSeriesFDRep_gl2ZMod3RegularTorusChar :
    Module.finrank ℂ ((hasUnipotentComplement_glTitsSystem (ZMod 3) 1).principalSeriesFDRep
      gl2ZMod3RegularTorusChar) = 4 := by
  rw [(hasUnipotentComplement_glTitsSystem (ZMod 3) 1).finrank_principalSeriesFDRep,
    index_gl2_zmod3_subgroupB]

/-- Self-pairing of the zero-dimensional Deligne–Lusztig character attached to
`gl2ZMod3RegularTorusChar` equals $1$. -/
theorem characterPairing_deligneLusztigZero_gl2ZMod3RegularTorusChar :
    ClassFunction.characterPairing
      ((hasUnipotentComplement_glTitsSystem (ZMod 3) 1).deligneLusztigZeroClassFunction
        (isUnit_natCard_subgroup _ isUnit_natCard_gl2_zmod3) gl2ZMod3RegularTorusChar)
      ((hasUnipotentComplement_glTitsSystem (ZMod 3) 1).deligneLusztigZeroClassFunction
        (isUnit_natCard_subgroup _ isUnit_natCard_gl2_zmod3) gl2ZMod3RegularTorusChar) = 1 := by
  rw [isSplit_glTitsSystem_zmod3.characterPairing_deligneLusztigZero isUnit_natCard_gl2_zmod3]
  change (Nat.card (MulAction.stabilizer (glTitsSystem (ZMod 3) 1).WeylGroup
    gl2ZMod3RegularTorusChar) : ℂ) = 1
  rw [stabilizer_gl2ZMod3RegularTorusChar_eq_bot, Subgroup.card_bot, Nat.cast_one]

/-- The Weyl stabilizer of the trivial torus character on $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$
is the entire Weyl group $\top$. -/
@[simp]
theorem stabilizer_gl2ZMod3_one_eq_top :
    MulAction.stabilizer (glTitsSystem (ZMod 3) 1).WeylGroup
      (1 : TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) →* ℂˣ) = ⊤ :=
  eq_top_iff.mpr fun w _ ↦ MulAction.mem_stabilizer_iff.mpr (TitsSystem.weylCharacterSMul_one w)

/-- The Weyl stabilizer of the trivial torus character on $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$
has cardinality $2$. -/
theorem natCard_stabilizer_gl2ZMod3_one :
    Nat.card (MulAction.stabilizer (glTitsSystem (ZMod 3) 1).WeylGroup
      (1 : TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) →* ℂˣ)) = 2 := by
  rw [stabilizer_gl2ZMod3_one_eq_top, Subgroup.card_top,
    Nat.card_congr (glTitsSystemWeylGroupMulEquivPerm (ZMod 3) 1).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

/-- The endomorphism space of the trivial principal-series representation of
$\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ has complex dimension $2$. -/
theorem finrank_end_principalSeriesFDRep_gl2ZMod3_one :
    Module.finrank ℂ
      ((hasUnipotentComplement_glTitsSystem (ZMod 3) 1).principalSeriesFDRep (1 : _ →* ℂˣ) ⟶
        (hasUnipotentComplement_glTitsSystem (ZMod 3) 1).principalSeriesFDRep (1 : _ →* ℂˣ)) =
      2 := by
  rw [isSplit_glTitsSystem_zmod3.finrank_end_principalSeriesFDRep,
    natCard_stabilizer_gl2ZMod3_one]

/-- **Reducible principal-series witness**: the complex principal-series representation of
$\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ induced from the trivial torus character is not simple. -/
theorem not_simple_principalSeriesFDRep_gl2ZMod3_one :
    ¬ Simple ((hasUnipotentComplement_glTitsSystem (ZMod 3) 1).principalSeriesFDRep
      (1 : TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) →* ℂˣ)) := by
  rw [isSplit_glTitsSystem_zmod3.simple_principalSeriesFDRep_iff isUnit_natCard_gl2_zmod3]
  refine fun hbot ↦ absurd (congrArg (fun H : Subgroup _ ↦ Nat.card H) hbot) ?_
  rw [natCard_stabilizer_gl2ZMod3_one, Subgroup.card_bot]; decide

end GL2ZMod3Witnesses

end PaperLib
