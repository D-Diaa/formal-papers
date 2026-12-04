module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Jet Subschemes of the Affine Line and Factorization Lattice Grassmannians

This module formalizes divisor factorization morphisms (`FactorizationMap`) and the
`IsFactorization` mixin for multi-divisor fiber families, constructs the single-point and
multi-point $N$-jet closed subschemes $\mathrm{Spec}(k[X] / J_N(a))$ and
$\mathrm{Spec}(k[X] / I_N(\underline{s}))$ of the affine line $\mathbb{A}^1_k = \mathrm{Spec}(k[X])$
together with their closed immersions, diagonal coalescence scheme isomorphisms, and Chinese
Remainder Theorem disjoint-coproduct scheme isomorphisms, proves that bounded $k[X]$-lattice
Beilinson–Drinfeld Grassmannians over these jet subschemes satisfy `IsFactorization` (with positive
and negative nontrivial witnesses), and establishes Borel affine Grassmannian fixed-point descent
along bijective Iwasawa projections.

## Main declarations

* `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.FactorizationMap`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.IsFactorization`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.FactorizationMap.diagEquiv`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.FactorizationMap.disjointEquiv`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.FactorizationMap.diagFixedPointsEquiv`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.FactorizationMap.disjointFixedPointsEquiv`:
  diagonal restriction and section maps, disjoint local projections and gluing maps, the
  `IsFactorization` mixin, and the induced fiber and equivariant fixed-point equivalences.
* `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.singleJetIdeal`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.multiJetIdeal`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.singleJetScheme`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.multiJetScheme`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.singleJetClosedImmersion`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.multiJetClosedImmersion`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.singleToMultiJetImmersion`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.multiJetDiagSchemeIso`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.multiJetCrtUliftRingEquiv`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.multiJetDisjointSchemeIso`:
  single-point and multi-point $N$-jet ideals and closed subschemes of
  $\mathbb{A}^1_k = \mathrm{Spec}(k[X])$, their canonical closed immersions, the diagonal
  coalescence scheme isomorphism, and the Chinese Remainder Theorem coproduct scheme isomorphism.
* `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.SingleLatticeGr`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.MultiLatticeGr`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.latticeDiagLinearEquiv`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.latticeProjLinearMap`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.latticeFactorizationMap`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.latticeCrtLinearEquiv`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.instIsFactorizationLatticeFactorizationMap`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.nontrivial_singleLatticeGr`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.nontrivial_multiLatticeGr`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.exists_isFactorization_two`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.exists_not_isFactorization_two`:
  bounded $k[X]$-lattice Beilinson–Drinfeld Grassmannian fibers, Chinese Remainder Theorem lattice
  factorization, and nontrivial positive and negative factorization witnesses.
* `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.mem_fixedPoints_of_equivariant_proj_eq`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.borelFixedPointsEquiv`,
  `PaperLib.AlgebraicGeometry.BeilinsonDrinfeld.exists_borelFixedPointsEquiv_nontrivial`:
  equivariant fixed-point descent $\mathrm{Gr}_{B_H} \simeq \mathrm{Fix}(\sigma_B)$ along bijective
  Iwasawa projections and a concrete nontrivial witness.
-/

public section

section FactorizationStructures

namespace PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

/-- Factorization morphism maps between an $r$-fold multi-divisor fiber family
$\{\mathcal{M}_{\underline{s}}\}_{\underline{s} \in D^r}$ and a single-divisor fiber family
$\{\mathcal{S}_s\}_{s \in D}$ over a divisor index type $D$. -/
@[ext]
structure FactorizationMap (r : ℕ) (D : Type*)
    (fiberMulti : (Fin r → D) → Type*) (fiberSingle : D → Type*) where
  /-- Restriction of an $r$-divisor modification over $\Delta(s) = (s, \dots, s)$ to a
  single-divisor modification at $s$. -/
  diagRestriction : ∀ s : D, fiberMulti (fun _ ↦ s) → fiberSingle s
  /-- Canonical diagonal embedding of a single-divisor modification at $s$ into the fiber over
  $\Delta(s) = (s, \dots, s)$. -/
  diagSection : ∀ s : D, fiberSingle s → fiberMulti (fun _ ↦ s)
  /-- Componentwise projection of an $r$-divisor modification over an injective tuple
  $\underline{s}$ to its $i$-th local component at $s_i$. -/
  disjointProj :
    ∀ (s : {s : Fin r → D // Function.Injective s}) (i : Fin r),
      fiberMulti s.1 → fiberSingle (s.1 i)
  /-- Gluing of $r$ single-divisor modifications over an injective tuple $\underline{s}$ into an
  $r$-divisor modification. -/
  disjointGluing :
    ∀ s : {s : Fin r → D // Function.Injective s},
      (∀ i : Fin r, fiberSingle (s.1 i)) → fiberMulti s.1

section MkSimp
variable {r : ℕ} {D : Type*} {fiberMulti : (Fin r → D) → Type*} {fiberSingle : D → Type*}
  (res : ∀ s : D, fiberMulti (fun _ ↦ s) → fiberSingle s)
  (sec : ∀ s : D, fiberSingle s → fiberMulti (fun _ ↦ s))
  (proj : ∀ (s : {s : Fin r → D // Function.Injective s}) (i : Fin r),
    fiberMulti s.1 → fiberSingle (s.1 i))
  (glue : ∀ s : {s : Fin r → D // Function.Injective s},
    (∀ i : Fin r, fiberSingle (s.1 i)) → fiberMulti s.1)

/-- Diagonal restriction projection of an explicitly constructed `FactorizationMap`. -/
@[simp] lemma FactorizationMap.mk_diagRestriction (s : D) (x : fiberMulti (fun _ ↦ s)) :
    (FactorizationMap.mk res sec proj glue).diagRestriction s x = res s x := rfl

/-- Diagonal section projection of an explicitly constructed `FactorizationMap`. -/
@[simp] lemma FactorizationMap.mk_diagSection (s : D) (y : fiberSingle s) :
    (FactorizationMap.mk res sec proj glue).diagSection s y = sec s y := rfl

/-- Disjoint-locus local projection of an explicitly constructed `FactorizationMap`. -/
@[simp] lemma FactorizationMap.mk_disjointProj (s : {s : Fin r → D // Function.Injective s})
    (i : Fin r) (x : fiberMulti s.1) :
    (FactorizationMap.mk res sec proj glue).disjointProj s i x = proj s i x := rfl

/-- Disjoint-locus gluing projection of an explicitly constructed `FactorizationMap`. -/
@[simp] lemma FactorizationMap.mk_disjointGluing (s : {s : Fin r → D // Function.Injective s})
    (y : ∀ i : Fin r, fiberSingle (s.1 i)) :
    (FactorizationMap.mk res sec proj glue).disjointGluing s y = glue s y := rfl
end MkSimp

/-- Mixin asserting that a `FactorizationMap` satisfies diagonal coalescence at every $s \in D$
and disjoint-locus factorization over every injective tuple $\underline{s} \in D^r$. -/
class IsFactorization {r : ℕ} {D : Type*}
    {fiberMulti : (Fin r → D) → Type*} {fiberSingle : D → Type*}
    (F : FactorizationMap r D fiberMulti fiberSingle) : Prop where
  /-- Left-inverse diagonal law $\mathrm{sec}_s(\mathrm{res}_s(x)) = x$. -/
  diagSection_diagRestriction :
    ∀ (s : D) (x : fiberMulti (fun _ ↦ s)), F.diagSection s (F.diagRestriction s x) = x
  /-- Right-inverse diagonal law $\mathrm{res}_s(\mathrm{sec}_s(y)) = y$. -/
  diagRestriction_diagSection :
    ∀ (s : D) (y : fiberSingle s), F.diagRestriction s (F.diagSection s y) = y
  /-- Gluing recovery law $\mathrm{glue}_{\underline{s}}((\mathrm{proj}_{\underline{s}, i}(x))_i) =
  x$ over an injective tuple $\underline{s}$. -/
  disjointGluing_disjointProj :
    ∀ (s : {s : Fin r → D // Function.Injective s}) (x : fiberMulti s.1),
      F.disjointGluing s (fun i ↦ F.disjointProj s i x) = x
  /-- Local projection recovery law
  $\mathrm{proj}_{\underline{s}, i}(\mathrm{glue}_{\underline{s}}(y)) = y_i$ over an injective
  tuple $\underline{s}$. -/
  disjointProj_disjointGluing :
    ∀ (s : {s : Fin r → D // Function.Injective s}) (y : ∀ i : Fin r, fiberSingle (s.1 i))
      (i : Fin r), F.disjointProj s i (F.disjointGluing s y) = y i

/-- Characterization of `IsFactorization` as the conjunction of the two diagonal inverse laws and
the two disjoint-locus inverse laws. -/
@[grind =]
lemma isFactorization_iff {r : ℕ} {D : Type*}
    {fiberMulti : (Fin r → D) → Type*} {fiberSingle : D → Type*}
    (F : FactorizationMap r D fiberMulti fiberSingle) :
    IsFactorization F ↔
      (∀ (s : D) (x : fiberMulti (fun _ ↦ s)), F.diagSection s (F.diagRestriction s x) = x) ∧
      (∀ (s : D) (y : fiberSingle s), F.diagRestriction s (F.diagSection s y) = y) ∧
      (∀ (s : {s : Fin r → D // Function.Injective s}) (x : fiberMulti s.1),
        F.disjointGluing s (fun i ↦ F.disjointProj s i x) = x) ∧
      (∀ (s : {s : Fin r → D // Function.Injective s}) (y : ∀ i : Fin r, fiberSingle (s.1 i))
        (i : Fin r), F.disjointProj s i (F.disjointGluing s y) = y i) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

namespace FactorizationMap

variable {r : ℕ} {D : Type*} {fiberMulti : (Fin r → D) → Type*} {fiberSingle : D → Type*}
  (F : FactorizationMap r D fiberMulti fiberSingle) [hF : IsFactorization F]

/-- Diagonal factorization equivalence $\mathcal{M}_{(s, \dots, s)} \simeq \mathcal{S}_s$ induced
by `[IsFactorization F]`. -/
def diagEquiv (s : D) : fiberMulti (fun _ ↦ s) ≃ fiberSingle s where
  toFun := F.diagRestriction s
  invFun := F.diagSection s
  left_inv := hF.diagSection_diagRestriction s
  right_inv := hF.diagRestriction_diagSection s

/-- Forward evaluation of `FactorizationMap.diagEquiv` as diagonal restriction. -/
@[simp, grind =]
lemma diagEquiv_apply (s : D) (x : fiberMulti (fun _ ↦ s)) :
    F.diagEquiv s x = F.diagRestriction s x := by rfl

/-- Inverse evaluation of `FactorizationMap.diagEquiv` as the diagonal section. -/
@[simp, grind =]
lemma diagEquiv_symm_apply (s : D) (y : fiberSingle s) :
    (F.diagEquiv s).symm y = F.diagSection s y := by rfl

/-- Underlying function of `FactorizationMap.diagEquiv` equals `F.diagRestriction s`. -/
lemma diagEquiv_def (s : D) :
    (F.diagEquiv s : fiberMulti (fun _ ↦ s) → fiberSingle s) = F.diagRestriction s := by rfl

/-- Disjoint-locus factorization equivalence
$\mathcal{M}_{\underline{s}} \simeq \prod_{i=0}^{r-1} \mathcal{S}_{s_i}$ over an injective divisor
tuple $\underline{s} \in D^r$. -/
def disjointEquiv {s : Fin r → D} (hs : Function.Injective s) :
    fiberMulti s ≃ ∀ i : Fin r, fiberSingle (s i) where
  toFun x i := F.disjointProj ⟨s, hs⟩ i x
  invFun := F.disjointGluing ⟨s, hs⟩
  left_inv := hF.disjointGluing_disjointProj ⟨s, hs⟩
  right_inv y := funext (hF.disjointProj_disjointGluing ⟨s, hs⟩ y)

/-- Componentwise forward evaluation of `FactorizationMap.disjointEquiv`. -/
@[simp, grind =]
lemma disjointEquiv_apply {s : Fin r → D} (hs : Function.Injective s) (x : fiberMulti s)
    (i : Fin r) : F.disjointEquiv hs x i = F.disjointProj ⟨s, hs⟩ i x := by rfl

/-- Inverse evaluation of `FactorizationMap.disjointEquiv` as disjoint-locus gluing. -/
@[simp, grind =]
lemma disjointEquiv_symm_apply {s : Fin r → D} (hs : Function.Injective s)
    (y : ∀ i : Fin r, fiberSingle (s i)) :
    (F.disjointEquiv hs).symm y = F.disjointGluing ⟨s, hs⟩ y := by rfl

/-- Explicit pointwise formula for `FactorizationMap.disjointEquiv`. -/
lemma disjointEquiv_def {s : Fin r → D} (hs : Function.Injective s) (x : fiberMulti s) :
    F.disjointEquiv hs x = fun i ↦ F.disjointProj ⟨s, hs⟩ i x := by rfl

section DiagFixedPoints

variable (s : D) (σ_multi : fiberMulti (fun _ ↦ s) → fiberMulti (fun _ ↦ s))
  (σ_single : fiberSingle s → fiberSingle s)
  (hDiagSigma : ∀ x, F.diagRestriction s (σ_multi x) = σ_single (F.diagRestriction s x))

/-- Diagonal fixed-point equivalence
$\mathrm{Fix}(\sigma_{\Delta(s)}) \simeq \mathrm{Fix}(\sigma_s)$ under `[IsFactorization F]` when
`F.diagRestriction s` intertwines $\sigma_{\Delta(s)}$ and $\sigma_s$. -/
def diagFixedPointsEquiv :
    Function.fixedPoints σ_multi ≃ Function.fixedPoints σ_single where
  toFun x := ⟨F.diagRestriction s x.1, by
    change σ_single (F.diagRestriction s x.1) = F.diagRestriction s x.1
    rw [← hDiagSigma x.1, x.2]⟩
  invFun y := ⟨F.diagSection s y.1, by
    change σ_multi (F.diagSection s y.1) = F.diagSection s y.1
    apply (F.diagEquiv s).injective
    change F.diagRestriction s (σ_multi (F.diagSection s y.1)) =
      F.diagRestriction s (F.diagSection s y.1)
    rw [hDiagSigma, hF.diagRestriction_diagSection s y.1, y.2]⟩
  left_inv x := Subtype.ext (hF.diagSection_diagRestriction s x.1)
  right_inv y := Subtype.ext (hF.diagRestriction_diagSection s y.1)

/-- Underlying fiber value of `FactorizationMap.diagFixedPointsEquiv`. -/
@[simp, grind =]
lemma coe_diagFixedPointsEquiv_apply (x : Function.fixedPoints σ_multi) :
    (F.diagFixedPointsEquiv s σ_multi σ_single hDiagSigma x).1 = F.diagRestriction s x.1 := by rfl

/-- Underlying fiber value of the inverse of `FactorizationMap.diagFixedPointsEquiv`. -/
@[simp, grind =]
lemma coe_diagFixedPointsEquiv_symm_apply (y : Function.fixedPoints σ_single) :
    ((F.diagFixedPointsEquiv s σ_multi σ_single hDiagSigma).symm y).1 =
      F.diagSection s y.1 := by rfl

end DiagFixedPoints

section DisjointFixedPoints

variable {s : Fin r → D} (hs : Function.Injective s)
  (σ_multi : fiberMulti s → fiberMulti s)
  (σ_single : ∀ i : Fin r, fiberSingle (s i) → fiberSingle (s i))
  (hDisjSigma :
    ∀ x i, F.disjointProj ⟨s, hs⟩ i (σ_multi x) = σ_single i (F.disjointProj ⟨s, hs⟩ i x))

/-- Disjoint-locus fixed-point equivalence
$\mathrm{Fix}(\sigma_{\underline{s}}) \simeq \prod_{i=0}^{r-1} \mathrm{Fix}(\sigma_{s_i})$ over an
injective tuple $\underline{s} \in D^r$ when each `F.disjointProj ⟨s, hs⟩ i` intertwines
$\sigma_{\underline{s}}$ and $\sigma_{s_i}$. -/
def disjointFixedPointsEquiv :
    Function.fixedPoints σ_multi ≃ ∀ i : Fin r, Function.fixedPoints (σ_single i) where
  toFun x i := ⟨F.disjointProj ⟨s, hs⟩ i x.1, by
    change σ_single i (F.disjointProj ⟨s, hs⟩ i x.1) = F.disjointProj ⟨s, hs⟩ i x.1
    rw [← hDisjSigma x.1 i, x.2]⟩
  invFun y := ⟨F.disjointGluing ⟨s, hs⟩ (fun i ↦ (y i).1), by
    change σ_multi (F.disjointGluing ⟨s, hs⟩ (fun i ↦ (y i).1)) =
      F.disjointGluing ⟨s, hs⟩ (fun i ↦ (y i).1)
    apply (F.disjointEquiv hs).injective
    funext i
    change F.disjointProj ⟨s, hs⟩ i (σ_multi (F.disjointGluing ⟨s, hs⟩ (fun j ↦ (y j).1))) =
      F.disjointProj ⟨s, hs⟩ i (F.disjointGluing ⟨s, hs⟩ (fun j ↦ (y j).1))
    rw [hDisjSigma, hF.disjointProj_disjointGluing ⟨s, hs⟩ (fun j ↦ (y j).1) i, (y i).2]⟩
  left_inv x := Subtype.ext (hF.disjointGluing_disjointProj ⟨s, hs⟩ x.1)
  right_inv y := funext fun i ↦ Subtype.ext
    (hF.disjointProj_disjointGluing ⟨s, hs⟩ (fun j ↦ (y j).1) i)

/-- Componentwise underlying fiber value of `FactorizationMap.disjointFixedPointsEquiv`. -/
@[simp, grind =]
lemma coe_disjointFixedPointsEquiv_apply (x : Function.fixedPoints σ_multi) (i : Fin r) :
    (F.disjointFixedPointsEquiv hs σ_multi σ_single hDisjSigma x i).1 =
      F.disjointProj ⟨s, hs⟩ i x.1 := by rfl

/-- Underlying fiber value of the inverse of `FactorizationMap.disjointFixedPointsEquiv`. -/
@[simp, grind =]
lemma coe_disjointFixedPointsEquiv_symm_apply
    (y : ∀ i : Fin r, Function.fixedPoints (σ_single i)) :
    ((F.disjointFixedPointsEquiv hs σ_multi σ_single hDisjSigma).symm y).1 =
      F.disjointGluing ⟨s, hs⟩ (fun i ↦ (y i).1) := by rfl

end DisjointFixedPoints

end FactorizationMap

end PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

end FactorizationStructures

section JetSubschemes

open _root_.AlgebraicGeometry CategoryTheory Limits Polynomial

/- Schemes in Mathlib live in `Scheme.{u}`, so base fields for affine jet subschemes live in
`Type u`. -/
universe u

namespace PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

section JetIdeals

variable {k : Type*} [Field k]

/-- Single-point $N$-jet ideal $J_N(a) = \langle (X - C(a))^N \rangle \subseteq k[X]$ over a field
$k$. -/
noncomputable def singleJetIdeal (N : ℕ) (a : k) : Ideal k[X] :=
  Ideal.span {(X - C a) ^ N}

/-- Explicit principal ideal formula for `singleJetIdeal`. -/
lemma singleJetIdeal_def (N : ℕ) (a : k) :
    singleJetIdeal N a = Ideal.span {(X - C a) ^ N} := by rfl

/-- Membership in `singleJetIdeal N a` is divisibility by $(X - C(a))^N$. -/
@[simp, grind =]
lemma mem_singleJetIdeal_iff (N : ℕ) (a : k) (f : k[X]) :
    f ∈ singleJetIdeal N a ↔ (X - C a) ^ N ∣ f :=
  Ideal.mem_span_singleton

/-- Multi-point $N$-jet ideal $I_N(\underline{s}) = \bigcap_{i=0}^{r-1} J_N(s_i) \subseteq k[X]$
for $\underline{s} \in k^r$. -/
@[expose] noncomputable def multiJetIdeal {r : ℕ} (N : ℕ) (s : Fin r → k) : Ideal k[X] :=
  ⨅ i : Fin r, singleJetIdeal N (s i)

/-- Explicit indexed-intersection formula for `multiJetIdeal`. -/
lemma multiJetIdeal_def {r : ℕ} (N : ℕ) (s : Fin r → k) :
    multiJetIdeal N s = ⨅ i : Fin r, singleJetIdeal N (s i) := rfl

/-- Membership in `multiJetIdeal N s` holds iff $(X - C(s_i))^N$ divides $f$ at every index $i$. -/
@[grind =]
lemma mem_multiJetIdeal_iff {r : ℕ} (N : ℕ) (s : Fin r → k) (f : k[X]) :
    f ∈ multiJetIdeal N s ↔ ∀ i : Fin r, (X - C (s i)) ^ N ∣ f := by
  simp [multiJetIdeal_def, Submodule.mem_iInf]

/-- The multi-point $N$-jet ideal $I_N(\underline{s})$ is contained in each component single-point
$N$-jet ideal $J_N(s_i)$. -/
lemma multiJetIdeal_le_singleJetIdeal {r : ℕ} (N : ℕ) (s : Fin r → k) (i : Fin r) :
    multiJetIdeal N s ≤ singleJetIdeal N (s i) :=
  iInf_le (fun j ↦ singleJetIdeal N (s j)) i

/-- Along the constant diagonal tuple $(a, \dots, a) \in k^r$ with $r \ge 1$, the multi-point
$N$-jet ideal coincides with `singleJetIdeal N a`. -/
lemma multiJetIdeal_const (N : ℕ) (r : ℕ) [NeZero r] (a : k) :
    multiJetIdeal (r := r) N (fun _ ↦ a) = singleJetIdeal N a := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (NeZero.pos r)
  exact iInf_const

/-- Over an injective point tuple $\underline{s} \in k^r$, the single-point $N$-jet ideals
`singleJetIdeal N (s i)` are pairwise coprime in $k[X]$. -/
lemma pairwise_isCoprime_singleJetIdeal {r : ℕ} (N : ℕ)
    {s : Fin r → k} (hs : Function.Injective s) :
    Pairwise (Function.onFun IsCoprime fun i ↦ singleJetIdeal N (s i)) := by
  intro i j hij
  rw [Function.onFun, singleJetIdeal_def, singleJetIdeal_def, Ideal.isCoprime_span_singleton_iff]
  apply IsCoprime.pow
  have hsne : s i ≠ s j := fun h ↦ hij (hs h)
  have hsub : s j - s i ≠ 0 := sub_ne_zero.mpr hsne.symm
  refine ⟨C (s j - s i)⁻¹, -C (s j - s i)⁻¹, ?_⟩
  calc C (s j - s i)⁻¹ * (X - C (s i)) + -C (s j - s i)⁻¹ * (X - C (s j))
      = C (s j - s i)⁻¹ * ((X - C (s i)) - (X - C (s j))) := by ring
    _ = C (s j - s i)⁻¹ * C (s j - s i) := by rw [sub_sub_sub_cancel_left, ← map_sub]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsub, map_one]

end JetIdeals

section AffineJetSchemes

variable {k : Type u} [Field k]

/-- Single-point $N$-jet closed subscheme $Z_N(a) = \mathrm{Spec}(k[X] / J_N(a))$ of
$\mathbb{A}^1_k$. -/
noncomputable abbrev singleJetScheme (N : ℕ) (a : k) : Scheme.{u} :=
  Spec (.of (k[X] ⧸ singleJetIdeal N a))

/-- Explicit affine spectrum formula for `singleJetScheme`. -/
lemma singleJetScheme_def (N : ℕ) (a : k) :
    singleJetScheme N a = Spec (.of (k[X] ⧸ singleJetIdeal N a)) := rfl

/-- Multi-point $N$-jet closed subscheme $Z_N(\underline{s}) =
\mathrm{Spec}(k[X] / I_N(\underline{s}))$ of $\mathbb{A}^1_k$. -/
noncomputable abbrev multiJetScheme {r : ℕ} (N : ℕ) (s : Fin r → k) : Scheme.{u} :=
  Spec (.of (k[X] ⧸ multiJetIdeal N s))

/-- Explicit affine spectrum formula for `multiJetScheme`. -/
lemma multiJetScheme_def {r : ℕ} (N : ℕ) (s : Fin r → k) :
    multiJetScheme N s = Spec (.of (k[X] ⧸ multiJetIdeal N s)) := rfl

/-- Canonical closed immersion $\mathrm{Spec}(k[X] / J_N(a)) \hookrightarrow \mathbb{A}^1_k$. -/
noncomputable def singleJetClosedImmersion (N : ℕ) (a : k) :
    singleJetScheme N a ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (singleJetIdeal N a)))

/-- Explicit quotient-map formula for `singleJetClosedImmersion`. -/
lemma singleJetClosedImmersion_def (N : ℕ) (a : k) :
    singleJetClosedImmersion N a =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (singleJetIdeal N a))) := by rfl

/-- Canonical closed immersion $\mathrm{Spec}(k[X] / I_N(\underline{s})) \hookrightarrow
\mathbb{A}^1_k$. -/
noncomputable def multiJetClosedImmersion {r : ℕ} (N : ℕ) (s : Fin r → k) :
    multiJetScheme N s ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (multiJetIdeal N s)))

/-- Explicit quotient-map formula for `multiJetClosedImmersion`. -/
lemma multiJetClosedImmersion_def {r : ℕ} (N : ℕ) (s : Fin r → k) :
    multiJetClosedImmersion N s =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (multiJetIdeal N s))) := by rfl

/-- Canonical closed immersion of the $i$-th single-point $N$-jet subscheme into the multi-point
$N$-jet subscheme $\mathrm{Spec}(k[X] / I_N(\underline{s}))$. -/
noncomputable def singleToMultiJetImmersion {r : ℕ} (N : ℕ) (s : Fin r → k) (i : Fin r) :
    singleJetScheme N (s i) ⟶ multiJetScheme N s :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.factor (multiJetIdeal_le_singleJetIdeal N s i)))

/-- Explicit quotient-factorization formula for `singleToMultiJetImmersion`. -/
lemma singleToMultiJetImmersion_def {r : ℕ} (N : ℕ) (s : Fin r → k) (i : Fin r) :
    singleToMultiJetImmersion N s i =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (multiJetIdeal_le_singleJetIdeal N s i))) := by rfl

/-- `singleJetClosedImmersion` is a closed immersion of schemes. -/
instance instIsClosedImmersionSingleJetClosedImmersion (N : ℕ) (a : k) :
    IsClosedImmersion (singleJetClosedImmersion N a) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- `multiJetClosedImmersion` is a closed immersion of schemes. -/
instance instIsClosedImmersionMultiJetClosedImmersion {r : ℕ} (N : ℕ) (s : Fin r → k) :
    IsClosedImmersion (multiJetClosedImmersion N s) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- `singleToMultiJetImmersion` is a closed immersion of schemes. -/
instance instIsClosedImmersionSingleToMultiJetImmersion {r : ℕ} (N : ℕ) (s : Fin r → k)
    (i : Fin r) :
    IsClosedImmersion (singleToMultiJetImmersion N s i) :=
  IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.factor_surjective (multiJetIdeal_le_singleJetIdeal N s i))

/-- Composing `singleToMultiJetImmersion` with `multiJetClosedImmersion` recovers
`singleJetClosedImmersion` at $s_i$. -/
@[simp, grind =]
theorem singleToMultiJetImmersion_comp {r : ℕ} (N : ℕ) (s : Fin r → k) (i : Fin r) :
    singleToMultiJetImmersion N s i ≫ multiJetClosedImmersion N s =
      singleJetClosedImmersion N (s i) := by
  rw [singleToMultiJetImmersion, multiJetClosedImmersion, singleJetClosedImmersion,
    ← Spec.map_comp]; rfl

end AffineJetSchemes

section JetSchemeDecompositions

variable {k : Type u} [Field k]

/-- Diagonal coalescence scheme isomorphism $\mathrm{Spec}(k[X] / I_N(a, \dots, a)) \cong
\mathrm{Spec}(k[X] / J_N(a))$ for $r \ge 1$. -/
noncomputable def multiJetDiagSchemeIso (N : ℕ) (r : ℕ) [NeZero r] (a : k) :
    multiJetScheme (r := r) N (fun _ ↦ a) ≅ singleJetScheme N a :=
  (Scheme.Spec.mapIso
    (Ideal.quotEquivOfEq (multiJetIdeal_const N r a)).toCommRingCatIso.op).symm

/-- Explicit `Scheme.Spec.mapIso` presentation of `multiJetDiagSchemeIso`. -/
lemma multiJetDiagSchemeIso_def (N : ℕ) (r : ℕ) [NeZero r] (a : k) :
    multiJetDiagSchemeIso N r a = (Scheme.Spec.mapIso
      (Ideal.quotEquivOfEq (multiJetIdeal_const N r a)).toCommRingCatIso.op).symm := by rfl

/-- Forward scheme morphism of `multiJetDiagSchemeIso`. -/
@[simp, grind =]
lemma multiJetDiagSchemeIso_hom (N : ℕ) (r : ℕ) [NeZero r] (a : k) :
    (multiJetDiagSchemeIso N r a).hom =
      Spec.map (CommRingCat.ofHom
        (Ideal.quotEquivOfEq (multiJetIdeal_const N r a)).symm.toRingHom) := by rfl

/-- Inverse scheme morphism of `multiJetDiagSchemeIso`. -/
@[simp, grind =]
lemma multiJetDiagSchemeIso_inv (N : ℕ) (r : ℕ) [NeZero r] (a : k) :
    (multiJetDiagSchemeIso N r a).inv =
      Spec.map (CommRingCat.ofHom
        (Ideal.quotEquivOfEq (multiJetIdeal_const N r a)).toRingHom) := by rfl

/-- Chinese Remainder Theorem ring isomorphism between $k[X] / I_N(\underline{s})$ and the
`ULift`-indexed product of single-point jet quotient rings over an injective tuple
$\underline{s}$. -/
noncomputable def multiJetCrtUliftRingEquiv {r : ℕ} (N : ℕ) {s : Fin r → k}
    (hs : Function.Injective s) :
    (k[X] ⧸ multiJetIdeal N s) ≃+*
      ∀ i : ULift.{u} (Fin r), (k[X] ⧸ singleJetIdeal N (s i.down)) :=
  (Ideal.quotientInfRingEquivPiQuotient (fun i ↦ singleJetIdeal N (s i))
    (pairwise_isCoprime_singleJetIdeal N hs)).trans
    (RingEquiv.piCongrLeft' (fun i ↦ k[X] ⧸ singleJetIdeal N (s i)) Equiv.ulift.symm)

/-- Explicit Chinese Remainder Theorem composition defining `multiJetCrtUliftRingEquiv`. -/
lemma multiJetCrtUliftRingEquiv_def {r : ℕ} (N : ℕ) {s : Fin r → k}
    (hs : Function.Injective s) :
    multiJetCrtUliftRingEquiv N hs =
      (Ideal.quotientInfRingEquivPiQuotient (fun i ↦ singleJetIdeal N (s i))
        (pairwise_isCoprime_singleJetIdeal N hs)).trans
        (RingEquiv.piCongrLeft' (fun i ↦ k[X] ⧸ singleJetIdeal N (s i)) Equiv.ulift.symm) := by rfl

/-- Coordinate evaluation of `multiJetCrtUliftRingEquiv`. -/
@[simp, grind =]
lemma multiJetCrtUliftRingEquiv_apply {r : ℕ} (N : ℕ) {s : Fin r → k} (hs : Function.Injective s)
    (x : k[X] ⧸ multiJetIdeal N s) (i : ULift.{u} (Fin r)) :
    multiJetCrtUliftRingEquiv N hs x i =
      Ideal.quotientInfRingEquivPiQuotient (fun j ↦ singleJetIdeal N (s j))
        (pairwise_isCoprime_singleJetIdeal N hs) x i.down := by rfl

/-- Inverse evaluation of `multiJetCrtUliftRingEquiv`. -/
@[simp, grind =]
lemma multiJetCrtUliftRingEquiv_symm_apply {r : ℕ} (N : ℕ) {s : Fin r → k}
    (hs : Function.Injective s)
    (g : ∀ i : ULift.{u} (Fin r), k[X] ⧸ singleJetIdeal N (s i.down)) :
    (multiJetCrtUliftRingEquiv N hs).symm g =
      (Ideal.quotientInfRingEquivPiQuotient (fun j ↦ singleJetIdeal N (s j))
        (pairwise_isCoprime_singleJetIdeal N hs)).symm (fun j ↦ g ⟨j⟩) := by rfl

/-- Disjoint-locus scheme isomorphism identifying the multi-point $N$-jet subscheme
$\mathrm{Spec}(k[X] / I_N(\underline{s}))$ over an injective divisor tuple $\underline{s} \in k^r$
with the scheme coproduct $\coprod_{i=0}^{r-1} \mathrm{Spec}(k[X] / J_N(s_i))$. -/
noncomputable def multiJetDisjointSchemeIso {r : ℕ} (N : ℕ) {s : Fin r → k}
    (hs : Function.Injective s) :
    (∐ fun i : ULift.{u} (Fin r) ↦ singleJetScheme N (s i.down)) ≅ multiJetScheme N s :=
  asIso (sigmaSpec (fun i : ULift.{u} (Fin r) ↦
    CommRingCat.of (k[X] ⧸ singleJetIdeal N (s i.down)))) ≪≫
    Scheme.Spec.mapIso (multiJetCrtUliftRingEquiv N hs).toCommRingCatIso.op

/-- Explicit formula for the forward morphism `(multiJetDisjointSchemeIso N hs).hom`. -/
lemma multiJetDisjointSchemeIso_def {r : ℕ} (N : ℕ) {s : Fin r → k} (hs : Function.Injective s) :
    (multiJetDisjointSchemeIso N hs).hom =
      sigmaSpec (fun i : ULift.{u} (Fin r) ↦
        CommRingCat.of (k[X] ⧸ singleJetIdeal N (s i.down))) ≫
        Spec.map (CommRingCat.ofHom (multiJetCrtUliftRingEquiv N hs).toRingHom) := by rfl

/-- Precomposing `(multiJetDisjointSchemeIso N hs).hom` with the $i$-th coproduct injection
recovers `singleToMultiJetImmersion N s i.down`. -/
@[simp, grind =]
theorem multiJetDisjointSchemeIso_ι {r : ℕ} (N : ℕ) {s : Fin r → k} (hs : Function.Injective s)
    (i : ULift.{u} (Fin r)) :
    Sigma.ι (fun j : ULift.{u} (Fin r) ↦ singleJetScheme N (s j.down)) i ≫
      (multiJetDisjointSchemeIso N hs).hom =
      singleToMultiJetImmersion N s i.down := by
  rw [multiJetDisjointSchemeIso_def, ← Category.assoc, ι_sigmaSpec, ← Spec.map_comp,
    singleToMultiJetImmersion]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
  rcases Submodule.Quotient.mk_surjective _ p with ⟨q, rfl⟩; rfl

end JetSchemeDecompositions

end PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

end JetSubschemes

section JetLatticeGrassmannians

open Polynomial

private lemma quotientInfRingEquivPiQuotient_apply_eq_factor {R : Type*} [CommRing R] {ι : Type*}
    [Finite ι] (I : ι → Ideal R) (hI : Pairwise (Function.onFun IsCoprime I))
    (x : R ⧸ ⨅ i, I i) (i : ι) :
    Ideal.quotientInfRingEquivPiQuotient I hI x i = Submodule.factor (iInf_le I i) x := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨p, rfl⟩
  rfl

namespace PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

/-- Single-point bounded $k[X]$-lattice Grassmannian fiber
$\mathrm{Sub}_{k[X]}((k[X] / J_N(a))^n)$ over $\mathrm{Spec}(k[X] / J_N(a))$. -/
abbrev SingleLatticeGr (k : Type*) [Field k] (n : Type*) (N : ℕ) (a : k) : Type _ :=
  Submodule k[X] (n → (k[X] ⧸ singleJetIdeal N a))

/-- Multi-point bounded $k[X]$-lattice Beilinson–Drinfeld Grassmannian fiber
$\mathrm{Sub}_{k[X]}((k[X] / I_N(\underline{s}))^n)$ over
$\mathrm{Spec}(k[X] / I_N(\underline{s}))$. -/
abbrev MultiLatticeGr (k : Type*) [Field k] (n : Type*) (N : ℕ) {r : ℕ}
    (s : Fin r → k) : Type _ :=
  Submodule k[X] (n → (k[X] ⧸ multiJetIdeal N s))

section LatticeMaps

variable {k : Type*} [Field k] (n : Type*) (N : ℕ)

/-- Canonical $k[X]$-linear equivalence between the diagonal jet quotient module over
$(a, \dots, a) \in k^r$ ($r \ge 1$) and the single-point jet quotient module at $a$. -/
noncomputable def latticeDiagLinearEquiv (r : ℕ) [NeZero r] (a : k) :
    (n → (k[X] ⧸ multiJetIdeal (r := r) N (fun _ ↦ a))) ≃ₗ[k[X]]
      (n → (k[X] ⧸ singleJetIdeal N a)) :=
  LinearEquiv.piCongrRight fun _ ↦ Submodule.quotEquivOfEq _ _ (multiJetIdeal_const N r a)

/-- Coordinatewise forward evaluation of `latticeDiagLinearEquiv`. -/
@[simp, grind =]
lemma latticeDiagLinearEquiv_apply (r : ℕ) [NeZero r] (a : k)
    (f : n → (k[X] ⧸ multiJetIdeal (r := r) N (fun _ ↦ a))) (j : n) :
    latticeDiagLinearEquiv n N r a f j =
      Submodule.quotEquivOfEq _ _ (multiJetIdeal_const N r a) (f j) := by rfl

/-- Coordinatewise inverse evaluation of `latticeDiagLinearEquiv`. -/
@[simp, grind =]
lemma latticeDiagLinearEquiv_symm_apply (r : ℕ) [NeZero r] (a : k)
    (g : n → (k[X] ⧸ singleJetIdeal N a)) (j : n) :
    (latticeDiagLinearEquiv n N r a).symm g j =
      (Submodule.quotEquivOfEq _ _ (multiJetIdeal_const N r a)).symm (g j) := by rfl

/-- Explicit `LinearEquiv.piCongrRight` presentation of `latticeDiagLinearEquiv`. -/
lemma latticeDiagLinearEquiv_def (r : ℕ) [NeZero r] (a : k) :
    latticeDiagLinearEquiv n N r a = LinearEquiv.piCongrRight fun _ ↦
      Submodule.quotEquivOfEq _ _ (multiJetIdeal_const N r a) := by rfl

/-- Canonical $k[X]$-linear local jet projection
$(k[X] / I_N(\underline{s}))^n \to (k[X] / J_N(s_i))^n$ at index $i$. -/
noncomputable def latticeProjLinearMap {r : ℕ} (s : Fin r → k) (i : Fin r) :
    (n → (k[X] ⧸ multiJetIdeal N s)) →ₗ[k[X]] (n → (k[X] ⧸ singleJetIdeal N (s i))) :=
  LinearMap.pi fun a ↦
    (Submodule.factor (multiJetIdeal_le_singleJetIdeal N s i)).comp (LinearMap.proj a)

/-- Coordinatewise evaluation of `latticeProjLinearMap`. -/
@[simp, grind =]
lemma latticeProjLinearMap_apply {r : ℕ} (s : Fin r → k) (i : Fin r)
    (f : n → (k[X] ⧸ multiJetIdeal N s)) (a : n) :
    latticeProjLinearMap n N s i f a =
      Submodule.factor (multiJetIdeal_le_singleJetIdeal N s i) (f a) := by rfl

/-- Explicit `LinearMap.pi` presentation of `latticeProjLinearMap`. -/
lemma latticeProjLinearMap_def {r : ℕ} (s : Fin r → k) (i : Fin r) :
    latticeProjLinearMap n N s i =
      LinearMap.pi fun a ↦
        (Submodule.factor (multiJetIdeal_le_singleJetIdeal N s i)).comp (LinearMap.proj a) := by rfl

/-- Chinese Remainder Theorem $k[X]$-linear equivalence between the multi-point jet quotient module
and the product of single-point jet quotient modules over an injective tuple $\underline{s}$. -/
noncomputable def latticeCrtLinearEquiv {r : ℕ} {s : Fin r → k} (hs : Function.Injective s) :
    (n → (k[X] ⧸ multiJetIdeal N s)) ≃ₗ[k[X]]
      ∀ i : Fin r, (n → (k[X] ⧸ singleJetIdeal N (s i))) :=
  let eRing : (k[X] ⧸ multiJetIdeal N s) ≃+* ∀ i : Fin r, k[X] ⧸ singleJetIdeal N (s i) :=
    Ideal.quotientInfRingEquivPiQuotient
      (fun i ↦ singleJetIdeal N (s i)) (pairwise_isCoprime_singleJetIdeal N hs)
  { LinearMap.pi fun i ↦ latticeProjLinearMap n N s i with
    invFun := fun g a ↦ eRing.symm (fun i ↦ g i a)
    left_inv := fun f ↦ by
      funext a
      change eRing.symm (fun i ↦ Submodule.factor
        (multiJetIdeal_le_singleJetIdeal N s i) (f a)) = f a
      have heq : (fun i ↦ Submodule.factor (multiJetIdeal_le_singleJetIdeal N s i) (f a)) =
          eRing (f a) := funext fun i ↦ (quotientInfRingEquivPiQuotient_apply_eq_factor
          (fun j ↦ singleJetIdeal N (s j)) (pairwise_isCoprime_singleJetIdeal N hs) (f a) i).symm
      rw [heq, eRing.symm_apply_apply]
    right_inv := fun g ↦ by
      funext i a
      change Submodule.factor (multiJetIdeal_le_singleJetIdeal N s i)
        (eRing.symm (fun j ↦ g j a)) = g i a
      have hfac := quotientInfRingEquivPiQuotient_apply_eq_factor
        (fun j ↦ singleJetIdeal N (s j))
        (pairwise_isCoprime_singleJetIdeal N hs) (eRing.symm (fun j ↦ g j a)) i
      exact hfac.symm.trans (congrFun (eRing.apply_symm_apply (fun j ↦ g j a)) i) }

/-- Componentwise forward evaluation of `latticeCrtLinearEquiv` via `latticeProjLinearMap`. -/
@[simp, grind =]
lemma latticeCrtLinearEquiv_apply {r : ℕ} {s : Fin r → k} (hs : Function.Injective s)
    (f : n → (k[X] ⧸ multiJetIdeal N s)) (i : Fin r) :
    latticeCrtLinearEquiv n N hs f i = latticeProjLinearMap n N s i f := by rfl

/-- Coordinatewise inverse evaluation of `latticeCrtLinearEquiv` via the CRT ring equivalence. -/
@[simp, grind =]
lemma latticeCrtLinearEquiv_symm_apply {r : ℕ} {s : Fin r → k} (hs : Function.Injective s)
    (g : ∀ i : Fin r, n → (k[X] ⧸ singleJetIdeal N (s i))) (a : n) :
    (latticeCrtLinearEquiv n N hs).symm g a =
      (Ideal.quotientInfRingEquivPiQuotient (fun i ↦ singleJetIdeal N (s i))
        (pairwise_isCoprime_singleJetIdeal N hs)).symm (fun i ↦ g i a) := by rfl

/-- Explicit componentwise formula for `latticeCrtLinearEquiv`. -/
lemma latticeCrtLinearEquiv_def {r : ℕ} {s : Fin r → k} (hs : Function.Injective s)
    (f : n → (k[X] ⧸ multiJetIdeal N s)) :
    latticeCrtLinearEquiv n N hs f = fun i ↦ latticeProjLinearMap n N s i f := by rfl

end LatticeMaps

section LatticeFactorization

variable (k : Type*) [Field k] (n : Type*) (N : ℕ) (r : ℕ) [NeZero r]

/-- Canonical `FactorizationMap` on bounded $k[X]$-lattice Grassmannians over $k^r$ ($r \ge 1$)
defined by submodule pushforward and intersection pullback. -/
noncomputable def latticeFactorizationMap :
    FactorizationMap r k (MultiLatticeGr k n N (r := r)) (SingleLatticeGr k n N) where
  diagRestriction a L := L.map (latticeDiagLinearEquiv n N r a).toLinearMap
  diagSection a M := M.map (latticeDiagLinearEquiv n N r a).symm.toLinearMap
  disjointProj s i L := L.map (latticeProjLinearMap n N s.1 i)
  disjointGluing s fam := ⨅ i : Fin r, (fam i).comap (latticeProjLinearMap n N s.1 i)

/-- Explicit constructor presentation of `latticeFactorizationMap`. -/
lemma latticeFactorizationMap_def :
    latticeFactorizationMap k n N r =
      { diagRestriction := fun a L ↦ L.map (latticeDiagLinearEquiv n N r a).toLinearMap
        diagSection := fun a M ↦ M.map (latticeDiagLinearEquiv n N r a).symm.toLinearMap
        disjointProj := fun s i L ↦ L.map (latticeProjLinearMap n N s.1 i)
        disjointGluing := fun s fam ↦
          ⨅ i : Fin r, (fam i).comap (latticeProjLinearMap n N s.1 i) } := by rfl

/-- Diagonal restriction component of `latticeFactorizationMap`. -/
@[simp, grind =]
lemma latticeFactorizationMap_diagRestriction (a : k)
    (L : MultiLatticeGr k n N (r := r) (fun _ ↦ a)) :
    (latticeFactorizationMap k n N r).diagRestriction a L =
      L.map (latticeDiagLinearEquiv n N r a).toLinearMap := by rfl

/-- Diagonal section component of `latticeFactorizationMap`. -/
@[simp, grind =]
lemma latticeFactorizationMap_diagSection (a : k) (M : SingleLatticeGr k n N a) :
    (latticeFactorizationMap k n N r).diagSection a M =
      M.map (latticeDiagLinearEquiv n N r a).symm.toLinearMap := by rfl

/-- Disjoint-locus local projection component of `latticeFactorizationMap`. -/
@[simp, grind =]
lemma latticeFactorizationMap_disjointProj (s : {s : Fin r → k // Function.Injective s})
    (i : Fin r) (L : MultiLatticeGr k n N s.1) :
    (latticeFactorizationMap k n N r).disjointProj s i L =
      L.map (latticeProjLinearMap n N s.1 i) := by rfl

/-- Disjoint-locus gluing component of `latticeFactorizationMap`. -/
@[simp, grind =]
lemma latticeFactorizationMap_disjointGluing (s : {s : Fin r → k // Function.Injective s})
    (fam : ∀ i : Fin r, SingleLatticeGr k n N (s.1 i)) :
    (latticeFactorizationMap k n N r).disjointGluing s fam =
      ⨅ i : Fin r, (fam i).comap (latticeProjLinearMap n N s.1 i) := by rfl

/-- Over any field $k$, rank type $n$, pole bound $N \ge 0$, and divisor multiplicity $r \ge 1$,
the bounded $k[X]$-lattice factorization map `latticeFactorizationMap` satisfies
`IsFactorization`. -/
instance instIsFactorizationLatticeFactorizationMap :
    IsFactorization (latticeFactorizationMap k n N r) where
  diagSection_diagRestriction a L := by
    rw [latticeFactorizationMap_diagRestriction, latticeFactorizationMap_diagSection,
      ← Submodule.map_comp]; ext x; simp
  diagRestriction_diagSection a M := by
    rw [latticeFactorizationMap_diagSection, latticeFactorizationMap_diagRestriction,
      ← Submodule.map_comp]; ext x; simp
  disjointGluing_disjointProj := fun ⟨s, hs⟩ L ↦ by
    classical
    rw [latticeFactorizationMap_disjointGluing]
    simp only [latticeFactorizationMap_disjointProj]
    refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦ (Submodule.mem_iInf _).mpr fun _ ↦ ⟨f, hf, rfl⟩
    rw [Submodule.mem_iInf] at hf
    let eCrt := latticeCrtLinearEquiv n N hs
    let M := fun j : Fin r ↦ n → k[X] ⧸ singleJetIdeal N (s j)
    have hSurj := Ideal.pi_mkQ_surjective (pairwise_isCoprime_singleJetIdeal N hs)
    have hsingle (i : Fin r) : eCrt.symm (Pi.single (M := M) i (eCrt f i)) ∈ L := by
      rcases hf i with ⟨g, hgL, hgi⟩
      rcases hSurj (Pi.single (M := fun j ↦ k[X] ⧸ singleJetIdeal N (s j)) i 1) with ⟨p, hp⟩
      have hpg : p • g = eCrt.symm (Pi.single (M := M) i (eCrt f i)) := by
        apply eCrt.injective
        rw [map_smul, eCrt.apply_symm_apply]
        ext j a
        have hpj : Ideal.Quotient.mk (singleJetIdeal N (s j)) p =
            Pi.single (M := fun j ↦ k[X] ⧸ singleJetIdeal N (s j)) i 1 j := congrFun hp j
        have hsmul : (p • eCrt g) j a =
            Ideal.Quotient.mk (singleJetIdeal N (s j)) p * eCrt g j a := rfl
        rw [hsmul, hpj]
        by_cases hji : j = i
        · subst hji
          simpa [eCrt] using congrFun hgi a
        · simp [M, Pi.single_eq_of_ne hji]
      exact hpg ▸ L.smul_mem p hgL
    have hsum : (∑ i : Fin r, eCrt.symm (Pi.single (M := M) i (eCrt f i))) = f := by
      apply eCrt.injective; rw [map_sum]; ext j a
      simp only [eCrt.apply_symm_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [M, Pi.single_eq_of_ne hij.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
    exact hsum ▸ Submodule.sum_mem L fun i _ ↦ hsingle i
  disjointProj_disjointGluing := fun ⟨s, hs⟩ fam i ↦ by
    classical
    rw [latticeFactorizationMap_disjointGluing, latticeFactorizationMap_disjointProj]
    refine le_antisymm (fun _ ⟨f, hf, hfv⟩ ↦ hfv ▸ ((Submodule.mem_iInf _).mp hf i)) fun v hv ↦ ?_
    let eCrt := latticeCrtLinearEquiv n N hs
    let vSingle := Pi.single (M := fun j ↦ n → k[X] ⧸ singleJetIdeal N (s j)) i v
    have hproj (j : Fin r) : latticeProjLinearMap n N s j (eCrt.symm vSingle) = vSingle j :=
      congrFun (eCrt.apply_symm_apply vSingle) j
    refine ⟨eCrt.symm vSingle, (Submodule.mem_iInf _).mpr fun j ↦ ?_,
      (hproj i).trans (by simp [vSingle])⟩
    rw [Submodule.mem_comap, hproj j]
    by_cases hji : j = i
    · subst hji
      simpa [vSingle] using hv
    · simp [vSingle, Pi.single_eq_of_ne hji]

end LatticeFactorization

/-- Whenever $n$ is nonempty and $N > 0$, each single-point bounded $k[X]$-lattice Grassmannian
fiber `SingleLatticeGr` is nontrivial. -/
theorem nontrivial_singleLatticeGr (k : Type*) [Field k] (n : Type*) [Nonempty n]
    (N : ℕ) (hN : 0 < N) (a : k) : Nontrivial (SingleLatticeGr k n N a) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  inhabit n
  have hmem : (fun _ : n ↦ (1 : k[X] ⧸ singleJetIdeal N a)) ∈
      (⊥ : SingleLatticeGr k n N a) := h ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  have hmemI : (1 : k[X]) ∈ singleJetIdeal N a :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hmem default)
  have hdeg := Polynomial.natDegree_le_of_dvd ((mem_singleJetIdeal_iff N a 1).mp hmemI)
    one_ne_zero
  rw [Polynomial.natDegree_one, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
    mul_one] at hdeg
  omega

/-- Whenever $n$ is nonempty, $r \ge 1$, and $N > 0$, each multi-point bounded $k[X]$-lattice
Grassmannian fiber `MultiLatticeGr` is nontrivial. -/
theorem nontrivial_multiLatticeGr (k : Type*) [Field k] (n : Type*) [Nonempty n]
    (N : ℕ) (hN : 0 < N) (r : ℕ) [NeZero r] (s : Fin r → k) :
    Nontrivial (MultiLatticeGr k n N s) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  inhabit n
  have i₀ : Fin r := ⟨0, NeZero.pos r⟩
  have hmem : (fun _ : n ↦ (1 : k[X] ⧸ multiJetIdeal N s)) ∈
      (⊥ : MultiLatticeGr k n N s) := h ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  have hmemMulti : (1 : k[X]) ∈ multiJetIdeal N s :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hmem default)
  have hmemSingle : (1 : k[X]) ∈ singleJetIdeal N (s i₀) :=
    multiJetIdeal_le_singleJetIdeal N s i₀ hmemMulti
  have hdeg := Polynomial.natDegree_le_of_dvd ((mem_singleJetIdeal_iff N (s i₀) 1).mp hmemSingle)
    one_ne_zero
  rw [Polynomial.natDegree_one, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
    mul_one] at hdeg
  omega

/-- Joint non-vacuity witness at divisor multiplicity $r = 2$ over $D = \mathbb{Q}$ with nontrivial
rank-$2$ single-point and multi-point lattice fibers and injective two-point divisor $(0, 1)$. -/
theorem exists_isFactorization_two :
    ∃ (D : Type) (_ : Nontrivial D) (s : Fin 2 → D) (_ : Function.Injective s)
      (fiberMulti : (Fin 2 → D) → Type) (fiberSingle : D → Type)
      (_ : ∀ t : Fin 2 → D, Nontrivial (fiberMulti t))
      (_ : ∀ d : D, Nontrivial (fiberSingle d))
      (F : FactorizationMap 2 D fiberMulti fiberSingle),
      IsFactorization F :=
  ⟨ℚ, inferInstance, fun i : Fin 2 ↦ (i.1 : ℚ), fun _ _ hij ↦ Fin.ext (Nat.cast_injective hij),
    MultiLatticeGr ℚ (Fin 2) 1 (r := 2), SingleLatticeGr ℚ (Fin 2) 1,
    fun t ↦ nontrivial_multiLatticeGr ℚ (Fin 2) 1 Nat.one_pos 2 t,
    fun a ↦ nontrivial_singleLatticeGr ℚ (Fin 2) 1 Nat.one_pos a,
    latticeFactorizationMap ℚ (Fin 2) 1 2, inferInstance⟩

/-- Non-tautology witness for `IsFactorization` at $r = 2$: collapsing diagonal restriction to the
bottom submodule while keeping `diagSection` unchanged violates `IsFactorization`. -/
theorem exists_not_isFactorization_two :
    ∃ F : FactorizationMap 2 ℚ (MultiLatticeGr ℚ (Fin 2) 1 (r := 2))
      (SingleLatticeGr ℚ (Fin 2) 1), ¬ IsFactorization F := by
  let Fvalid := latticeFactorizationMap ℚ (Fin 2) 1 2
  refine ⟨{ Fvalid with diagRestriction := fun _ _ ↦ ⊥ }, fun hF ↦ ?_⟩
  have : Nontrivial (SingleLatticeGr ℚ (Fin 2) 1 0) :=
    nontrivial_singleLatticeGr ℚ (Fin 2) 1 Nat.one_pos 0
  exact bot_ne_top (hF.diagRestriction_diagSection 0 ⊤)

end PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

end JetLatticeGrassmannians

section BorelGrassmannianDescent

namespace PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

section EquivariantDescent

variable {GrBH GrH GrB GrG : Type*} (σ_B : GrB → GrB) (σ_G : GrG → GrG)
  (π_H : GrBH ≃ GrH) (π_G : GrB ≃ GrG) (hπG_sigma : ∀ x : GrB, π_G (σ_B x) = σ_G (π_G x))
  (ι_G : GrH ≃ Function.fixedPoints σ_G) (ι_B : GrBH → GrB)
  (hComm : ∀ y : GrBH, π_G (ι_B y) = (ι_G (π_H y)).1)

include hπG_sigma hComm in
/-- Under an equivariant bijection $\pi_G : \mathrm{Gr}_B \simeq \mathrm{Gr}_G$, a bijection
$\pi_H : \mathrm{Gr}_{B_H} \simeq \mathrm{Gr}_H$, a fixed-point equivalence
$\iota_G : \mathrm{Gr}_H \simeq \mathrm{Fix}(\sigma_G)$, and a map
$\iota_B : \mathrm{Gr}_{B_H} \to \mathrm{Gr}_B$ with $\pi_G(\iota_B(y)) = \iota_G(\pi_H(y))$,
every image $\iota_B(y)$ belongs to $\mathrm{Fix}(\sigma_B)$. -/
theorem mem_fixedPoints_of_equivariant_proj_eq (y : GrBH) :
    ι_B y ∈ Function.fixedPoints σ_B := by
  change σ_B (ι_B y) = ι_B y
  apply π_G.injective
  rw [hπG_sigma, hComm]
  exact (ι_G (π_H y)).2

/-- Canonical Borel affine Grassmannian fixed-point equivalence
$\mathrm{Gr}_{B_H} \simeq \mathrm{Fix}(\sigma_B)$ induced by a map
$\iota_B : \mathrm{Gr}_{B_H} \to \mathrm{Gr}_B$ compatible with bijective Iwasawa projections. -/
def borelFixedPointsEquiv : GrBH ≃ Function.fixedPoints σ_B where
  toFun y := ⟨ι_B y,
    mem_fixedPoints_of_equivariant_proj_eq σ_B σ_G π_H π_G hπG_sigma ι_G ι_B hComm y⟩
  invFun x := π_H.symm (ι_G.symm ⟨π_G x.1, by
    change σ_G (π_G x.1) = π_G x.1
    rw [← hπG_sigma x.1, x.2]⟩)
  left_inv y := by
    dsimp only
    have h1 : (⟨π_G (ι_B y), by
        change σ_G (π_G (ι_B y)) = π_G (ι_B y)
        rw [← hπG_sigma (ι_B y),
          mem_fixedPoints_of_equivariant_proj_eq σ_B σ_G π_H π_G hπG_sigma ι_G ι_B hComm y]⟩ :
        Function.fixedPoints σ_G) = ι_G (π_H y) :=
      Subtype.ext (hComm y)
    rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv x := Subtype.ext <| π_G.injective <| by
    dsimp only; rw [hComm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Underlying point evaluation of `borelFixedPointsEquiv`. -/
@[simp, grind =]
lemma coe_borelFixedPointsEquiv_apply (y : GrBH) :
    (borelFixedPointsEquiv σ_B σ_G π_H π_G hπG_sigma ι_G ι_B hComm y).1 = ι_B y := by rfl

/-- Inverse evaluation of `borelFixedPointsEquiv`. -/
@[simp, grind =]
lemma borelFixedPointsEquiv_symm_apply (x : Function.fixedPoints σ_B) :
    (borelFixedPointsEquiv σ_B σ_G π_H π_G hπG_sigma ι_G ι_B hComm).symm x =
      π_H.symm (ι_G.symm ⟨π_G x.1, by
        change σ_G (π_G x.1) = π_G x.1
        rw [← hπG_sigma x.1, x.2]⟩) := by rfl

/-- Explicit subtype formula for `borelFixedPointsEquiv`. -/
lemma borelFixedPointsEquiv_def (y : GrBH) :
    borelFixedPointsEquiv σ_B σ_G π_H π_G hπG_sigma ι_G ι_B hComm y =
      ⟨ι_B y,
        mem_fixedPoints_of_equivariant_proj_eq σ_B σ_G π_H π_G hπG_sigma ι_G ι_B hComm y⟩ := by rfl

end EquivariantDescent

/-- Concrete nontrivial witness for `borelFixedPointsEquiv` on $\mathbb{Z} \times \mathbb{Z}$ with
the non-identity coordinate-swap involution $\sigma(a, b) = (b, a)$ and nontrivial diagonal
subgroup locus $\mathbb{Z}$. -/
theorem exists_borelFixedPointsEquiv_nontrivial :
    ∃ (GrBH GrH GrB GrG : Type) (_ : Nontrivial GrBH)
      (σ_B : GrB → GrB) (σ_G : GrG → GrG) (_ : σ_B ≠ id)
      (π_H : GrBH ≃ GrH) (π_G : GrB ≃ GrG)
      (hπG_sigma : ∀ x : GrB, π_G (σ_B x) = σ_G (π_G x))
      (ι_G : GrH ≃ Function.fixedPoints σ_G) (ι_B : GrBH → GrB)
      (hComm : ∀ y : GrBH, π_G (ι_B y) = (ι_G (π_H y)).1),
      Function.Bijective (borelFixedPointsEquiv σ_B σ_G π_H π_G hπG_sigma ι_G ι_B hComm) := by
  let swap : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.2, p.1)
  have hswap_ne : swap ≠ id := by
    intro h
    have h01 : swap (0, 1) = (0, 1) := congrFun h (0, 1)
    exact zero_ne_one (Prod.mk.inj h01).1.symm
  let ιG : ℤ ≃ Function.fixedPoints swap :=
    { toFun := fun z ↦ ⟨(z, z), rfl⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨a, b⟩, hp⟩ ↦ by
        obtain rfl : b = a := (Prod.mk.inj hp).1; rfl }
  refine ⟨ℤ, ℤ, ℤ × ℤ, ℤ × ℤ, inferInstance, swap, swap, hswap_ne,
    Equiv.refl ℤ, Equiv.refl (ℤ × ℤ), fun _ ↦ rfl, ιG, fun z ↦ (z, z), fun _ ↦ rfl, ?_⟩
  exact (borelFixedPointsEquiv swap swap (Equiv.refl ℤ) (Equiv.refl (ℤ × ℤ))
    (fun _ ↦ rfl) ιG (fun z ↦ (z, z)) (fun _ ↦ rfl)).bijective

end PaperLib.AlgebraicGeometry.BeilinsonDrinfeld

end BorelGrassmannianDescent
