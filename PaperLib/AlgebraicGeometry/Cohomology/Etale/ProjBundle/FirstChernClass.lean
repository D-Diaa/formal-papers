module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import PaperLib.AlgebraicGeometry.Sites.ZariskiComparison
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH
public import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.Topology.Sheaves.Functors

/-!
# Small Étale First Chern Class and Equivariant Torsor Leray Naturality

This module constructs the small étale Kummer first Chern class
$c_1 : \mathrm{Pic}(X) \to H^2_{\mathrm{ét}}(X, \mu_n)$ on any scheme $X$ with
$n \in \Gamma(X, \mathcal{O}_X)^\times$, factoring through the Zariski $\mathbb{G}_m$-torsor of
nowhere-vanishing sections $\mathrm{Pic}(X) \hookrightarrow H^1_{\mathrm{Zar}}(X, \mathbb{G}_m)$,
the Zariski-to-étale Leray edge homomorphism
$H^1_{\mathrm{Zar}}(X, \mathbb{G}_m) \hookrightarrow H^1_{\mathrm{ét}}(X, \mathbb{G}_m)$, and the
degree-$1$ small étale Kummer connecting map
$\delta_n : H^1_{\mathrm{ét}}(X, \mathbb{G}_m) \to H^2_{\mathrm{ét}}(X, \mu_n)$. We also establish
general equivariant torsor naturality for Leray edge homomorphisms along site morphisms, pullback
and modulus-reduction naturality of $\delta_n$, and injectivity of
$\mathrm{Pic}(X) \hookrightarrow H^1_{\mathrm{ét}}(X, \mathbb{G}_m)$. All proofs use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.smallEtaleGmCohomologyPullback`, `PaperLib.smallEtaleMuCohomologyPullback`,
  `PaperLib.smallEtaleKummerDeltaOne`, `PaperLib.smallEtaleKummerDeltaOne_naturality`,
  `PaperLib.smallEtaleMuModReduction`, `PaperLib.smallEtaleKummerDeltaOne_modReduction`:
  small étale Kummer connecting map and its compatibilities.
* `PaperLib.zariskiToEtaleGmH1`, `PaperLib.injective_zariskiToEtaleGmH1`,
  `PaperLib.equivSheafH_lerayEdge_of_equivariant`: Zariski-to-étale comparison and equivariant
  torsor Leray naturality.
* `PaperLib.lineBundleZariskiTorsor`, `PaperLib.lineBundleToZariskiGmH1`,
  `PaperLib.injective_lineBundleToZariskiGmH1`, `PaperLib.lineBundleToEtaleGmH1`,
  `PaperLib.injective_lineBundleToEtaleGmH1`, `PaperLib.etaleFirstChernClass`,
  `PaperLib.etaleFirstChernClass_modReduction`: first Chern class from $\mathrm{Pic}(X)$.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter III.
-/

public noncomputable section

open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u u₁ u₂ v₁ v₂

namespace PaperLib

/-! ### 1. Small Étale Kummer Connecting Homomorphism and Zariski-to-Étale Comparison -/

section EtaleKummerComparison

/-- Covariant morphism $\mathbb{G}_{m,Y} \to f_{*,\mathrm{ét}} \mathbb{G}_{m,X}$ on
$Y_{\mathrm{ét}}$. -/
@[expose] def smallEtaleGmPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.smallEtaleGm ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj X.smallEtaleGm where
  hom :=
    { app U := AddCommGrpCat.ofHom <| MonoidHom.toAdditive
        (Units.map (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom.toMonoidHom)
      naturality {U V} φ := by
        ext u; apply Additive.toMul.injective; apply Units.ext
        exact congr($(f.smallEtaleStructureSheafPushforwardHom.hom.naturality φ) u.toMul.val) }

/-- Adjoint pullback morphism $f^*_{\mathrm{ét}} \mathbb{G}_{m,Y} \to \mathbb{G}_{m,X}$. -/
@[expose] def smallEtaleGmPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj Y.smallEtaleGm ⟶ X.smallEtaleGm :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _).symm (smallEtaleGmPushforwardHom f)

/-- Contravariant pullback $f^* : H^q_{\mathrm{ét}}(Y, \mathbb{G}_m) \to+
H^q_{\mathrm{ét}}(X, \mathbb{G}_m)$. -/
@[expose] def smallEtaleGmCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) :
    Y.smallEtaleGm.H q →+ X.smallEtaleGm.H q :=
  (f.smallEtaleLerayEdge X.smallEtaleGm q).comp (Sheaf.H.map (smallEtaleGmPushforwardHom f) q)

/-- Evaluation of `smallEtaleGmCohomologyPullback` via the Leray edge map. -/
lemma smallEtaleGmCohomologyPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ)
    (y : Y.smallEtaleGm.H q) :
    smallEtaleGmCohomologyPullback f q y =
      f.smallEtaleLerayEdge X.smallEtaleGm q (Sheaf.H.map (smallEtaleGmPushforwardHom f) q y) :=
  rfl

lemma smallEtaleGmCohomologyPullback_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ)
    (y : Y.smallEtaleGm.H q) :
    smallEtaleGmCohomologyPullback f q y =
      Sheaf.H.map (smallEtaleGmPullbackHom f) q
        (f.smallEtaleCohomologyPullback Y.smallEtaleGm q y) := by
  change f.smallEtaleLerayEdge X.smallEtaleGm q (Sheaf.H.map _ q y) = _
  rw [Scheme.Hom.smallEtaleLerayEdge_apply, Scheme.Hom.smallEtaleCohomologyPullback_naturality,
    ← Sheaf.H.map_comp_apply]; rfl

/-- Covariant morphism $\mu_{n,Y} \to f_{*,\mathrm{ét}} \mu_{n,X}$ on $Y_{\mathrm{ét}}$. -/
@[expose] def smallEtaleMuPushforwardHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    Y.smallEtaleMu n ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj (X.smallEtaleMu n) where
  hom :=
    { app U := AddCommGrpCat.ofHom <| MonoidHom.toAdditive
        (restrictRootsOfUnity (f.smallEtaleStructureSheafPushforwardHom.hom.app U).hom n)
      naturality {U V} φ := by
        ext u; apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        exact congr($(f.smallEtaleStructureSheafPushforwardHom.hom.naturality φ) u.toMul.val.val) }

/-- Adjoint pullback morphism $f^*_{\mathrm{ét}} \mu_{n,Y} \to \mu_{n,X}$. -/
@[expose] def smallEtaleMuPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (f.smallEtalePullback AddCommGrpCat.{u}).obj (Y.smallEtaleMu n) ⟶ X.smallEtaleMu n :=
  ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _).symm (smallEtaleMuPushforwardHom f n)

/-- Contravariant pullback $f^* : H^q_{\mathrm{ét}}(Y, \mu_n) \to+
H^q_{\mathrm{ét}}(X, \mu_n)$. -/
@[expose] def smallEtaleMuCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n q : ℕ) :
    (Y.smallEtaleMu n).H q →+ (X.smallEtaleMu n).H q :=
  (f.smallEtaleLerayEdge (X.smallEtaleMu n) q).comp
    (Sheaf.H.map (smallEtaleMuPushforwardHom f n) q)

/-- Evaluation of `smallEtaleMuCohomologyPullback` via the Leray edge map. -/
lemma smallEtaleMuCohomologyPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (n q : ℕ)
    (y : (Y.smallEtaleMu n).H q) :
    smallEtaleMuCohomologyPullback f n q y =
      f.smallEtaleLerayEdge (X.smallEtaleMu n) q
        (Sheaf.H.map (smallEtaleMuPushforwardHom f n) q y) :=
  rfl

lemma smallEtaleMuCohomologyPullback_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (n q : ℕ)
    (y : (Y.smallEtaleMu n).H q) :
    smallEtaleMuCohomologyPullback f n q y =
      Sheaf.H.map (smallEtaleMuPullbackHom f n) q
        (f.smallEtaleCohomologyPullback (Y.smallEtaleMu n) q y) := by
  change f.smallEtaleLerayEdge (X.smallEtaleMu n) q (Sheaf.H.map _ q y) = _
  rw [Scheme.Hom.smallEtaleLerayEdge_apply, Scheme.Hom.smallEtaleCohomologyPullback_naturality,
    ← Sheaf.H.map_comp_apply]; rfl

/-- Pullback of the Kummer short complex along any scheme morphism $f : X \to Y$. -/
def smallEtaleKummerPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (Y.smallEtaleKummerShortComplex n).map (f.smallEtalePullback AddCommGrpCat.{u}) ⟶
      X.smallEtaleKummerShortComplex n where
  τ₁ := smallEtaleMuPullbackHom f n
  τ₂ := smallEtaleGmPullbackHom f
  τ₃ := smallEtaleGmPullbackHom f
  comm₁₂ := by
    change smallEtaleMuPullbackHom f n ≫ X.smallEtaleMuToGm n =
      (f.smallEtalePullback AddCommGrpCat.{u}).map (Y.smallEtaleMuToGm n) ≫
        smallEtaleGmPullbackHom f
    apply ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _).injective
    dsimp only [smallEtaleMuPullbackHom, smallEtaleGmPullbackHom]
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext ⟨U⟩ u
    let u' : Additive (rootsOfUnity n Γ(U.left, ⊤)) := u
    let v : Additive (rootsOfUnity n Γ((f.smallEtaleBaseChange.obj U).left, ⊤)) :=
      (smallEtaleMuPushforwardHom f n).hom.app (op U) u'
    change (X.smallEtaleMuToGm n).hom.app (op (f.smallEtaleBaseChange.obj U)) v =
      (smallEtaleGmPushforwardHom f).hom.app (op U) ((Y.smallEtaleMuToGm n).hom.app (op U) u')
    rw [Scheme.smallEtaleMuToGm_app_apply, Scheme.smallEtaleMuToGm_app_apply]; rfl
  comm₂₃ := by
    change smallEtaleGmPullbackHom f ≫ X.smallEtalePowHom n =
      (f.smallEtalePullback AddCommGrpCat.{u}).map (Y.smallEtalePowHom n) ≫
        smallEtaleGmPullbackHom f
    apply ((f.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _).injective
    dsimp only [smallEtaleGmPullbackHom]
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      Equiv.apply_symm_apply]
    ext ⟨U⟩ u
    let u' : Additive Γ(U.left, ⊤)ˣ := u
    let v : Additive Γ((f.smallEtaleBaseChange.obj U).left, ⊤)ˣ :=
      (smallEtaleGmPushforwardHom f).hom.app (op U) u'
    change (X.smallEtalePowHom n).hom.app (op (f.smallEtaleBaseChange.obj U)) v =
      (smallEtaleGmPushforwardHom f).hom.app (op U) ((Y.smallEtalePowHom n).hom.app (op U) u')
    rw [Scheme.smallEtalePowHom_app_apply, Scheme.smallEtalePowHom_app_apply]
    apply Additive.toMul.injective; apply Units.ext
    exact (map_pow (f.smallEtaleStructureSheafPushforwardHom.hom.app (op U)).hom
      u'.toMul.val n).symm

/-- Invertibility of `n` in `Γ(Y, ⊤)` pulls back along any morphism $f : X \to Y$. -/
lemma isUnit_natCast_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (hn : IsUnit (n : Γ(Y, ⊤))) : IsUnit (n : Γ(X, ⊤)) := by
  simpa only [map_natCast] using hn.map f.appTop.hom

/-- Degree-$1$ Kummer connecting homomorphism $\delta_n : H^1_{\mathrm{ét}}(X, \mathbb{G}_m)
\to+ H^2_{\mathrm{ét}}(X, \mu_n)$. -/
@[expose] def smallEtaleKummerDeltaOne (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    X.smallEtaleGm.H 1 →+ (X.smallEtaleMu n).H 2 :=
  Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex X n hn) 1 2 rfl

/-- Naturality of the degree-$1$ Kummer connecting homomorphism along any morphism $f : X \to Y$. -/
theorem smallEtaleKummerDeltaOne_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (x : Y.smallEtaleGm.H 1) :
    smallEtaleMuCohomologyPullback f n 2 (smallEtaleKummerDeltaOne Y n hnY x) =
      smallEtaleKummerDeltaOne X n (isUnit_natCast_of_hom f hnY)
        (smallEtaleGmCohomologyPullback f 1 x) := by
  rw [smallEtaleMuCohomologyPullback_eq, smallEtaleGmCohomologyPullback_eq]
  exact Sheaf.H.map_pullback_δ (f.smallEtalePullback AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison (Scheme.shortExact_smallEtaleKummerShortComplex Y n hnY)
    (Scheme.shortExact_smallEtaleKummerShortComplex X n (isUnit_natCast_of_hom f hnY))
    (smallEtaleKummerPullbackHom f n) 1 2 rfl x

/-- Modulus reduction $\mu_{m'} \to \mu_m$ sending $\zeta \mapsto \zeta^{m'/m}$ for $m \mid m'$. -/
@[expose] def smallEtaleMuModReduction (X : Scheme.{u}) {m m' : ℕ} (h : m ∣ m') :
    X.smallEtaleMu m' ⟶ X.smallEtaleMu m where
  hom :=
    { app U := AddCommGrpCat.ofHom <| MonoidHom.toAdditive
        { toFun := fun ζ ↦ ⟨ζ.1 ^ (m' / m), by
            rw [mem_rootsOfUnity', Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel h]
            exact (mem_rootsOfUnity' m' _).mp ζ.2⟩
          map_one' := Subtype.ext (one_pow _)
          map_mul' := fun _ _ ↦ Subtype.ext (mul_pow _ _ _) }
      naturality {U V} φ := by
        cases U with | op U => cases V with | op V =>
        ext u; apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        exact (map_pow φ.unop.left.appTop.hom u.toMul.1.1 (m' / m)).symm }

/-- On sections over any étale $X$-scheme $U$, `smallEtaleMuModReduction` raises roots of unity
to the $(m' / m)$-th power. -/
@[simp]
lemma smallEtaleMuModReduction_app_apply (X : Scheme.{u}) {m m' : ℕ} (h : m ∣ m')
    (U : X.Etaleᵒᵖ) (ζ : Additive (rootsOfUnity m' Γ(U.unop.left, ⊤))) :
    ((smallEtaleMuModReduction X h).hom.app U ζ :
      Additive (rootsOfUnity m Γ(U.unop.left, ⊤))).toMul.1 = ζ.toMul.1 ^ (m' / m) :=
  rfl

/-- For $m = m' \ge 1$, modulus reduction $\mu_m \to \mu_m$ is the identity morphism. -/
@[simp]
lemma smallEtaleMuModReduction_self (X : Scheme.{u}) (m : ℕ) [NeZero m] :
    smallEtaleMuModReduction X (dvd_refl m) = 𝟙 (X.smallEtaleMu m) := by
  ext ⟨U⟩ u; let u' : Additive (rootsOfUnity m Γ(U.left, ⊤)) := u
  apply Additive.toMul.injective; apply Subtype.ext
  change ((smallEtaleMuModReduction X (dvd_refl m)).hom.app (op U) u' :
      Additive (rootsOfUnity m Γ(U.left, ⊤))).toMul.1 = u'.toMul.1
  rw [smallEtaleMuModReduction_app_apply, Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne m)), pow_one]

/-- Modulus reduction $\mu_{m'} \to \mu_m$ commutes with pullback along any morphism. -/
theorem smallEtaleMuModReduction_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {m m' : ℕ} (h : m ∣ m')
    (q : ℕ) (y : (Y.smallEtaleMu m').H q) :
    Sheaf.H.map (smallEtaleMuModReduction X h) q (smallEtaleMuCohomologyPullback f m' q y) =
      smallEtaleMuCohomologyPullback f m q (Sheaf.H.map (smallEtaleMuModReduction Y h) q y) := by
  change Sheaf.H.map _ q (f.smallEtaleLerayEdge _ q (Sheaf.H.map _ q y)) =
    f.smallEtaleLerayEdge _ q (Sheaf.H.map _ q (Sheaf.H.map _ q y))
  rw [← f.smallEtaleLerayEdge_naturality, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
  refine congrArg (fun φ ↦ f.smallEtaleLerayEdge (X.smallEtaleMu m) q (Sheaf.H.map φ q y)) ?_
  ext ⟨U⟩ u; apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
  exact (map_pow (f.smallEtaleStructureSheafPushforwardHom.hom.app (op U)).hom
    u.toMul.1.1 (m' / m)).symm

/-- Compatibility of the Kummer connecting homomorphism $\delta_n$ with modulus reduction. -/
theorem smallEtaleKummerDeltaOne_modReduction (X : Scheme.{u}) {m m' : ℕ} (h : m ∣ m')
    (hn : IsUnit (m : Γ(X, ⊤))) (hn' : IsUnit (m' : Γ(X, ⊤))) (x : X.smallEtaleGm.H 1) :
    Sheaf.H.map (smallEtaleMuModReduction X h) 2 (smallEtaleKummerDeltaOne X m' hn' x) =
      smallEtaleKummerDeltaOne X m hn x := by
  let φ : X.smallEtaleKummerShortComplex m' ⟶ X.smallEtaleKummerShortComplex m :=
    { τ₁ := smallEtaleMuModReduction X h, τ₂ := X.smallEtalePowHom (m' / m), τ₃ := 𝟙 X.smallEtaleGm
      comm₁₂ := by
        change smallEtaleMuModReduction X h ≫ X.smallEtaleMuToGm m =
          X.smallEtaleMuToGm m' ≫ X.smallEtalePowHom (m' / m)
        ext ⟨U⟩ u
        let u' : Additive (rootsOfUnity m' Γ(U.left, ⊤)) := u
        let v : Additive (rootsOfUnity m Γ(U.left, ⊤)) :=
          (smallEtaleMuModReduction X h).hom.app (op U) u'
        change (X.smallEtaleMuToGm m).hom.app (op U) v =
          (X.smallEtalePowHom (m' / m)).hom.app (op U) ((X.smallEtaleMuToGm m').hom.app (op U) u')
        rw [Scheme.smallEtaleMuToGm_app_apply, Scheme.smallEtaleMuToGm_app_apply,
          Scheme.smallEtalePowHom_app_apply]; rfl
      comm₂₃ := by
        change X.smallEtalePowHom (m' / m) ≫ X.smallEtalePowHom m =
          X.smallEtalePowHom m' ≫ 𝟙 X.smallEtaleGm
        ext ⟨U⟩ u
        let u' : Additive Γ(U.left, ⊤)ˣ := u
        change (X.smallEtalePowHom m).hom.app (op U)
            ((X.smallEtalePowHom (m' / m)).hom.app (op U) u') =
          (X.smallEtalePowHom m').hom.app (op U) u'
        rw [Scheme.smallEtalePowHom_app_apply, Scheme.smallEtalePowHom_app_apply,
          Scheme.smallEtalePowHom_app_apply, toMul_ofMul, ← pow_mul, Nat.div_mul_cancel h] }
  have hnat := (Sheaf.H.δ_naturality 1 2 rfl
    (Scheme.shortExact_smallEtaleKummerShortComplex X m' hn')
    (Scheme.shortExact_smallEtaleKummerShortComplex X m hn) φ x).symm
  change Sheaf.H.map (smallEtaleMuModReduction X h) 2 (smallEtaleKummerDeltaOne X m' hn' x) =
    smallEtaleKummerDeltaOne X m hn (Sheaf.H.map (𝟙 X.smallEtaleGm) 1 x) at hnat
  rwa [Sheaf.H.map_id_apply] at hnat

/-- Additivity of the étale-to-Zariski sheaf pushforward functor. -/
instance instAdditiveSmallEtaleToOpensPushforward (X : Scheme.{u}) :
    (X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Additivity of the Zariski-to-étale sheaf pullback functor. -/
instance instAdditiveOpensToSmallEtalePullback (X : Scheme.{u}) :
    (X.opensToSmallEtalePullback AddCommGrpCat.{u}).Additive :=
  (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u}).left_adjoint_additive

/-- Finite-colimit preservation of the Zariski-to-étale sheaf pullback functor. -/
instance instPreservesFiniteColimitsOpensToSmallEtalePullback (X : Scheme.{u}) :
    PreservesFiniteColimits (X.opensToSmallEtalePullback AddCommGrpCat.{u}) :=
  have : PreservesColimitsOfSize.{0, 0} (X.opensToSmallEtalePullback AddCommGrpCat.{u}) :=
    (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u}).leftAdjoint_preservesColimits
  inferInstance

/-- The Zariski sheaf of units $\mathbb{G}_{m, X_{\mathrm{Zar}}} := \varepsilon_{X,*}
\mathbb{G}_{m, X_{\mathrm{ét}}}$ on $\mathrm{Opens}(X)$. -/
abbrev zariskiGm (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (X.smallEtaleToOpensPushforward AddCommGrpCat.{u}).obj X.smallEtaleGm

/-- Constant-sheaf comparison iso $\varepsilon_X^* \mathbb{Z}_{\mathrm{Zar}} \cong
\mathbb{Z}_{\mathrm{ét}}$. -/
@[expose] def opensToSmallEtaleConstantSheafIso (X : Scheme.{u}) :
    (X.opensToSmallEtalePullback AddCommGrpCat.{u}).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (.of (ULift ℤ))) ≅
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift ℤ)) :=
  X.opensToEtale.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) X.smallEtaleTopology (.of (ULift ℤ))

/-- Canonical injective comparison map $H^1_{\mathrm{Zar}}(X, \mathbb{G}_m) \hookrightarrow
H^1_{\mathrm{ét}}(X, \mathbb{G}_m)$ via the Zariski-to-étale Leray edge homomorphism. -/
@[expose] def zariskiToEtaleGmH1 (X : Scheme.{u}) : (zariskiGm X).H 1 →+ X.smallEtaleGm.H 1 :=
  Sheaf.H.lerayEdge (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
    (opensToSmallEtaleConstantSheafIso X).inv X.smallEtaleGm 1

/-- `zariskiToEtaleGmH1 X` is injective for every scheme $X$. -/
theorem injective_zariskiToEtaleGmH1 (X : Scheme.{u}) :
    Function.Injective (zariskiToEtaleGmH1 X) :=
  Sheaf.H.lerayEdge_one_injective (X.opensToSmallEtaleAdjunction AddCommGrpCat.{u})
    (opensToSmallEtaleConstantSheafIso X).inv X.smallEtaleGm

end EtaleKummerComparison

/-! ### 2. Equivariant Torsor Naturality for Leray Edge Homomorphisms -/

section EquivSheafHLerayEdge

private lemma abelianSheafToGrpSheaf_map_toAdd {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {F G : Sheaf J AddCommGrpCat.{u}} (φ : F ⟶ G) (U : Cᵒᵖ)
    (g : ((abelianSheafToGrpSheaf J).obj F).obj.obj U) :
    ((abelianSheafToGrpSheafObjEquiv G U).symm
      (((abelianSheafToGrpSheaf J).map φ).hom.app U g)).toAdd =
      φ.hom.app U ((abelianSheafToGrpSheafObjEquiv F U).symm g).toAdd := by
  have h := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ U
    ((abelianSheafToGrpSheafObjEquiv F U).symm g)
  rw [MulEquiv.apply_symm_apply] at h; rw [h, MulEquiv.symm_apply_apply, toAdd_ofAdd]

private lemma zeroMulEquivSections_lerayEdge {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{u} J K)]
    (eZ : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
      (u.sheafPullback AddCommGrpCat.{u} J K).obj
        ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift ℤ))))
    (heZ : u.sheafPullbackConstantSheafHom AddCommGrpCat.{u} J K (.of (ULift ℤ)) ≫ eZ = 𝟙 _)
    (G : Sheaf K AddCommGrpCat.{u})
    (x : ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj G).H 0) (U : Cᵒᵖ) :
    ((abelianSheafToGrpSheafObjEquiv G (op (u.obj U.unop))).symm
      ((Sheaf.H.zeroMulEquivSections G (.ofAdd (Sheaf.H.lerayEdge
        (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K) eZ G 0 x))).1
          (op (u.obj U.unop)))).toAdd =
      ((abelianSheafToGrpSheafObjEquiv
        ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj G) U).symm
        ((Sheaf.H.zeroMulEquivSections
          ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj G) (.ofAdd x)).1 U)).toAdd := by
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
  let pb := u.sheafPullback AddCommGrpCat.{u} J K
  rw [Sheaf.H.zeroMulEquivSections_apply_coe, Sheaf.H.zeroMulEquivSections_apply_coe,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd, toAdd_ofAdd]
  obtain ⟨f, rfl⟩ := (Ext.addEquiv₀ (X := (constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift ℤ)))
    (Y := (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj G)).symm.surjective x
  have hmk : Ext.addEquiv₀.symm f = Ext.mk₀ f := rfl
  have h1 : Ext.addEquiv₀ (Sheaf.H.lerayEdge adj eZ G 0 (Ext.addEquiv₀.symm f)) =
      eZ ≫ pb.map f ≫ adj.counit.app G := by
    rw [hmk, Sheaf.H.lerayEdge_apply, Sheaf.H.map_apply, Sheaf.H.pullback_apply,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]
    exact Ext.addEquiv₀.apply_symm_apply _
  have h3 : adj.homEquiv _ G (pb.map f ≫ adj.counit.app G) = f := by
    rw [adj.homEquiv_naturality_left, Adjunction.homEquiv_unit, adj.right_triangle_components,
      Category.comp_id]
  have h4 := congrArg (fun α ↦ α.app U (ULift.up (1 : ℤ)))
    (u.homEquiv_sheafPullbackConstantSheafHom_comp AddCommGrpCat.{u} J K (.of (ULift ℤ))
      (eZ ≫ pb.map f ≫ adj.counit.app G))
  change ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _
      (adj.homEquiv _ G (u.sheafPullbackConstantSheafHom AddCommGrpCat.{u} J K (.of (ULift ℤ)) ≫
        eZ ≫ pb.map f ≫ adj.counit.app G))).app U (ULift.up (1 : ℤ)) =
    ((sheafificationAdjunction K AddCommGrpCat.{u}).homEquiv _ G
      (eZ ≫ pb.map f ≫ adj.counit.app G)).app (op (u.obj U.unop)) (ULift.up (1 : ℤ)) at h4
  have h3' : adj.homEquiv
      ((presheafToSheaf J AddCommGrpCat.{u}).obj ((Functor.const Cᵒᵖ).obj _)) G
      (u.sheafPullbackConstantSheafHom AddCommGrpCat.{u} J K (.of (ULift ℤ)) ≫
        eZ ≫ pb.map f ≫ adj.counit.app G) = f := by
    rw [← Category.assoc, heZ, Category.id_comp]; exact h3
  have h4' : ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv
        ((Functor.const Cᵒᵖ).obj (.of (ULift.{u} ℤ))) _ f).app U (ULift.up (1 : ℤ)) =
      ((sheafificationAdjunction K AddCommGrpCat.{u}).homEquiv
        ((Functor.const Dᵒᵖ).obj (.of (ULift.{u} ℤ))) G
        (eZ ≫ pb.map f ≫ adj.counit.app G)).app (op (u.obj U.unop)) (ULift.up (1 : ℤ)) :=
    (congrArg (fun φ ↦ ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv
      ((Functor.const Cᵒᵖ).obj (.of (ULift.{u} ℤ))) _ φ).app U (ULift.up (1 : ℤ))) h3').symm.trans
      h4
  have h5 : ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv
        ((Functor.const Cᵒᵖ).obj (.of (ULift.{u} ℤ))) _
        (Ext.addEquiv₀ (Ext.addEquiv₀.symm f))).app U (ULift.up (1 : ℤ)) =
      ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv
        ((Functor.const Cᵒᵖ).obj (.of (ULift.{u} ℤ))) _ f).app U (ULift.up (1 : ℤ)) :=
    congrArg (fun φ ↦ ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv
      ((Functor.const Cᵒᵖ).obj (.of (ULift.{u} ℤ))) _ φ).app U (ULift.up (1 : ℤ)))
      (Ext.addEquiv₀.apply_symm_apply f)
  exact (congrArg (fun φ ↦ ((sheafificationAdjunction K AddCommGrpCat.{u}).homEquiv
    ((Functor.const Dᵒᵖ).obj (.of (ULift.{u} ℤ))) G φ).app
    (op (u.obj U.unop)) (ULift.up (1 : ℤ))) h1).trans (h4'.symm.trans h5.symm)

private lemma mk_eq_connecting_of_lift {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.HasSheafCompose (CategoryTheory.forget GrpCat.{u})]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact)
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj S.X₁))
    (u : P.sheaf ⟶ (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf J).obj S.X₂)).sheaf)
    (hu : ∀ U a p, u.hom.app U (a • p) =
      ((abelianSheafToGrpSheaf J).map S.f).hom.app U a • u.hom.app U p)
    (q : ((sheafCompose J (CategoryTheory.forget GrpCat.{u})).obj
      ((abelianSheafToGrpSheaf J).obj S.X₃)).obj.sections)
    (hq : ∀ U p, (u ≫ (sheafCompose J (CategoryTheory.forget GrpCat.{u})).map
      ((abelianSheafToGrpSheaf J).map S.g)).hom.app U p = q.1 U) :
    Sheaf.NonabelianH1.mk P = Sheaf.NonabelianH1.connecting hS.isGroupExtension q := by
  rw [Sheaf.NonabelianH1.connecting_def]
  let uVal (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) : ((abelianSheafToGrpSheaf J).obj S.X₂).obj.obj U :=
    u.hom.app U p
  exact Sheaf.NonabelianH1.mk_eq_mk_of_hom ⟨ObjectProperty.homMk
    { app U := ↾fun p ↦ (hS.isGroupExtension.liftsObjEquiv q U).symm ⟨uVal U p, hq U p⟩
      naturality U V g := by
        ext p; refine (hS.isGroupExtension.liftsObjEquiv q V).injective (Subtype.ext ?_)
        change ((hS.isGroupExtension.liftsObjEquiv q V)
          ((hS.isGroupExtension.liftsObjEquiv q V).symm ⟨uVal V (P.sheaf.obj.map g p), hq V _⟩)).1
          = ((hS.isGroupExtension.liftsObjEquiv q V) ((hS.isGroupExtension.lifts q).sheaf.obj.map g
            ((hS.isGroupExtension.liftsObjEquiv q U).symm ⟨uVal U p, hq U p⟩))).1
        rw [Equiv.apply_symm_apply, hS.isGroupExtension.liftsObjEquiv_map, Equiv.apply_symm_apply]
        exact NatTrans.naturality_apply u.hom g p },
    fun U a p ↦ (hS.isGroupExtension.liftsObjEquiv q U).injective (Subtype.ext <| by
      change ((hS.isGroupExtension.liftsObjEquiv q U)
          ((hS.isGroupExtension.liftsObjEquiv q U).symm ⟨uVal U (a • p), hq U _⟩)).1 =
        ((hS.isGroupExtension.liftsObjEquiv q U)
          (a • (hS.isGroupExtension.liftsObjEquiv q U).symm ⟨uVal U p, hq U p⟩)).1
      rw [Equiv.apply_symm_apply, hS.isGroupExtension.liftsObjEquiv_smul, Equiv.apply_symm_apply]
      exact hu U a p)⟩

private lemma exists_leray_diff_section {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{u})]
    (u : C ⥤ D) [u.IsContinuous J K]
    {F I₁ : Sheaf J AddCommGrpCat.{u}} {G I₂ : Sheaf K AddCommGrpCat.{u}}
    (f₁ : F ⟶ I₁) (f₂ : G ⟶ I₂)
    (φ : F ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj G)
    (β : I₁ ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj I₂)
    (hβ : f₁ ≫ β = φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map f₂)
    (PC : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj F))
    (PD : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj G))
    (τ : PC.sheaf ⟶ (u.sheafPushforwardContinuous (Type u) J K).obj PD.sheaf)
    (hτ : ∀ (U : Cᵒᵖ) (a : F.obj.obj U) (p : PC.sheaf.obj.obj U),
      let q : PD.sheaf.obj.obj (op (u.obj U.unop)) := τ.hom.app U p
      let q' : PD.sheaf.obj.obj (op (u.obj U.unop)) :=
        τ.hom.app U (abelianSheafToGrpSheafObjEquiv F U (.ofAdd a) • p)
      q' = abelianSheafToGrpSheafObjEquiv G (op (u.obj U.unop)) (.ofAdd (φ.hom.app U a)) • q)
    (uC : PC.sheaf ⟶ (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf J).obj I₁)).sheaf)
    (huC : ∀ U a p, uC.hom.app U (a • p) =
      ((abelianSheafToGrpSheaf J).map f₁).hom.app U a • uC.hom.app U p)
    (uD : PD.sheaf ⟶ (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf K).obj I₂)).sheaf)
    (huD : ∀ U a p, uD.hom.app U (a • p) =
      ((abelianSheafToGrpSheaf K).map f₂).hom.app U a • uD.hom.app U p) :
    ∃ b : ((sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})).obj
        ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj I₂)).obj.sections,
      ∀ (U : Cᵒᵖ) (p : PC.sheaf.obj.obj U),
        let uC_val : ((abelianSheafToGrpSheaf J).obj I₁).obj.obj U := uC.hom.app U p
        let uD_val : ((abelianSheafToGrpSheaf K).obj I₂).obj.obj (op (u.obj U.unop)) :=
          uD.hom.app (op (u.obj U.unop)) (τ.hom.app U p)
        let βp : I₂.obj.obj (op (u.obj U.unop)) :=
          β.hom.app U ((abelianSheafToGrpSheafObjEquiv I₁ U).symm uC_val).toAdd
        b.1 U = ((abelianSheafToGrpSheafObjEquiv I₂ (op (u.obj U.unop))).symm uD_val).toAdd -
          βp := by
  let uC_val (U : Cᵒᵖ) (p : PC.sheaf.obj.obj U) : ((abelianSheafToGrpSheaf J).obj I₁).obj.obj U :=
    uC.hom.app U p
  let uD_val (U : Dᵒᵖ) (p : PD.sheaf.obj.obj U) : ((abelianSheafToGrpSheaf K).obj I₂).obj.obj U :=
    uD.hom.app U p
  let βVal (U : Cᵒᵖ) (x : I₁.obj.obj U) : I₂.obj.obj (op (u.obj U.unop)) := β.hom.app U x
  let dVal (U : Cᵒᵖ) (p : PC.sheaf.obj.obj U) : I₂.obj.obj (op (u.obj U.unop)) :=
    ((abelianSheafToGrpSheafObjEquiv I₂ (op (u.obj U.unop))).symm
      (uD_val (op (u.obj U.unop)) (τ.hom.app U p))).toAdd -
      βVal U ((abelianSheafToGrpSheafObjEquiv I₁ U).symm (uC_val U p)).toAdd
  let d : PC.sheaf ⟶ (sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})).obj
      ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj I₂) := ObjectProperty.homMk
    { app U := ↾fun p ↦ dVal U p
      naturality U V g := by
        ext p
        have h1 : uD_val (op (u.obj V.unop)) (τ.hom.app V (PC.sheaf.obj.map g p)) =
            ((abelianSheafToGrpSheaf K).obj I₂).obj.map (u.map g.unop).op
              (uD_val (op (u.obj U.unop)) (τ.hom.app U p)) :=
          (congrArg (uD_val (op (u.obj V.unop))) (NatTrans.naturality_apply τ.hom g p)).trans
            (NatTrans.naturality_apply uD.hom (u.map g.unop).op (τ.hom.app U p))
        have h2 : uC_val V (PC.sheaf.obj.map g p) =
            ((abelianSheafToGrpSheaf J).obj I₁).obj.map g (uC_val U p) :=
          NatTrans.naturality_apply uC.hom g p
        change dVal V (PC.sheaf.obj.map g p) = I₂.obj.map (u.map g.unop).op (dVal U p)
        dsimp only [dVal]; rw [h1, h2, map_sub (I₂.obj.map (u.map g.unop).op).hom]; congr 1
        · have hD := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv I₂ (u.map g.unop).op
            ((abelianSheafToGrpSheafObjEquiv I₂ _).symm
              (uD_val (op (u.obj U.unop)) (τ.hom.app U p)))
          rw [MulEquiv.apply_symm_apply] at hD; rw [hD, MulEquiv.symm_apply_apply, toAdd_ofAdd]
        · have hC := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv I₁ g
            ((abelianSheafToGrpSheafObjEquiv I₁ U).symm (uC_val U p))
          rw [MulEquiv.apply_symm_apply] at hC; rw [hC, MulEquiv.symm_apply_apply, toAdd_ofAdd]
          exact NatTrans.naturality_apply β.hom g _ }
  obtain ⟨b, hb⟩ := PC.exists_sections_eq_of_smul_invariant d fun U a p ↦ by
    let a₀ : F.obj.obj U := ((abelianSheafToGrpSheafObjEquiv F U).symm a).toAdd
    let φa₀ : G.obj.obj (op (u.obj U.unop)) := φ.hom.app U a₀
    rw [show a = abelianSheafToGrpSheafObjEquiv F U (.ofAdd a₀) by simp [a₀]]
    have hβa : βVal U (f₁.hom.app U a₀) = f₂.hom.app (op (u.obj U.unop)) φa₀ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hβ) U) a₀
    change dVal U (abelianSheafToGrpSheafObjEquiv F U (.ofAdd a₀) • p) = dVal U p
    dsimp only [dVal]
    let q : PD.sheaf.obj.obj (op (u.obj U.unop)) := τ.hom.app U p
    have hD1 := congrArg (uD_val (op (u.obj U.unop))) (hτ U a₀ p)
    have hD2 : uD_val (op (u.obj U.unop))
        (abelianSheafToGrpSheafObjEquiv G (op (u.obj U.unop)) (.ofAdd φa₀) • q) =
        ((abelianSheafToGrpSheaf K).map f₂).hom.app (op (u.obj U.unop))
          (abelianSheafToGrpSheafObjEquiv G (op (u.obj U.unop)) (.ofAdd φa₀)) *
          uD_val (op (u.obj U.unop)) q := huD _ _ q
    have hC2 : uC_val U (abelianSheafToGrpSheafObjEquiv F U (.ofAdd a₀) • p) =
        ((abelianSheafToGrpSheaf J).map f₁).hom.app U
          (abelianSheafToGrpSheafObjEquiv F U (.ofAdd a₀)) * uC_val U p := huC U _ p
    rw [hD1, hD2, hC2, MulEquiv.map_mul, MulEquiv.map_mul, toAdd_mul, toAdd_mul,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd, toAdd_ofAdd,
      toAdd_ofAdd, toAdd_ofAdd]
    have hβadd : βVal U (f₁.hom.app U a₀ +
        ((abelianSheafToGrpSheafObjEquiv I₁ U).symm (uC_val U p)).toAdd) =
        βVal U (f₁.hom.app U a₀) +
        βVal U ((abelianSheafToGrpSheafObjEquiv I₁ U).symm (uC_val U p)).toAdd :=
      map_add (β.hom.app U).hom _ _
    rw [hβadd, hβa]; abel
  exact ⟨b, fun U p ↦ (hb U p).symm⟩

private lemma equivSheafH_lerayEdge_diff_eq {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    [GrothendieckTopology.HasSheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})]
    [GrothendieckTopology.HasSheafCompose J (CategoryTheory.forget GrpCat.{u})]
    [GrothendieckTopology.HasSheafCompose K (CategoryTheory.forget GrpCat.{u})]
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{u} J K)]
    (eZ : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
      (u.sheafPullback AddCommGrpCat.{u} J K).obj
        ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift ℤ))))
    (heZ : u.sheafPullbackConstantSheafHom AddCommGrpCat.{u} J K (.of (ULift ℤ)) ≫ eZ = 𝟙 _)
    {T : C} (huT : IsTerminal (u.obj T))
    {F : Sheaf J AddCommGrpCat.{u}} {G : Sheaf K AddCommGrpCat.{u}}
    {SF : ShortComplex (Sheaf J AddCommGrpCat.{u})}
    {SG : ShortComplex (Sheaf K AddCommGrpCat.{u})}
    (β : SF.X₂ ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj SG.X₂)
    (γ : SF.X₃ ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj SG.X₃)
    (hγ : SF.g ≫ γ = β ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map SG.g)
    (PC : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj F))
    (PD : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj G))
    (τ : PC.sheaf ⟶ (u.sheafPushforwardContinuous (Type u) J K).obj PD.sheaf)
    (uC : PC.sheaf ⟶ (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf J).obj SF.X₂)).sheaf)
    (uD : PD.sheaf ⟶ (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf K).obj SG.X₂)).sheaf)
    (qC : ((sheafCompose J (CategoryTheory.forget GrpCat.{u})).obj
      ((abelianSheafToGrpSheaf J).obj SF.X₃)).obj.sections)
    (hqC : ∀ U p, (uC ≫ (sheafCompose J (CategoryTheory.forget GrpCat.{u})).map
      ((abelianSheafToGrpSheaf J).map SF.g)).hom.app U p = qC.1 U)
    (qD : ((sheafCompose K (CategoryTheory.forget GrpCat.{u})).obj
      ((abelianSheafToGrpSheaf K).obj SG.X₃)).obj.sections)
    (hqD : ∀ U p, (uD ≫ (sheafCompose K (CategoryTheory.forget GrpCat.{u})).map
      ((abelianSheafToGrpSheaf K).map SG.g)).hom.app U p = qD.1 U)
    (b : ((sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})).obj
      ((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj SG.X₂)).obj.sections)
    (hb : ∀ (U : Cᵒᵖ) (p : PC.sheaf.obj.obj U),
      let uC_val : ((abelianSheafToGrpSheaf J).obj SF.X₂).obj.obj U := uC.hom.app U p
      let uD_val : ((abelianSheafToGrpSheaf K).obj SG.X₂).obj.obj (op (u.obj U.unop)) :=
        uD.hom.app (op (u.obj U.unop)) (τ.hom.app U p)
      let βp : SG.X₂.obj.obj (op (u.obj U.unop)) :=
        β.hom.app U ((abelianSheafToGrpSheafObjEquiv SF.X₂ U).symm uC_val).toAdd
      b.1 U = ((abelianSheafToGrpSheafObjEquiv SG.X₂ (op (u.obj U.unop))).symm uD_val).toAdd - βp)
    (yD : SG.X₃.H 0)
    (hyD_eq : yD = Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K) eZ SG.X₃ 0
      (Sheaf.H.map γ 0 ((Sheaf.H.zeroMulEquivSections SF.X₃).symm qC).toAdd)) :
    ∃ z : SG.X₂.H 0,
      ((Sheaf.H.zeroMulEquivSections SG.X₃).symm qD).toAdd - yD = Sheaf.H.map SG.g 0 z := by
  let pf := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
  let bGrp : (((abelianSheafToGrpSheaf J).obj (pf.obj SG.X₂)).obj ⋙
      CategoryTheory.forget GrpCat.{u}).sections :=
    ⟨fun U ↦ abelianSheafToGrpSheafObjEquiv (pf.obj SG.X₂) U (.ofAdd (b.1 U)),
      fun {U V} g ↦ (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (pf.obj SG.X₂) g
        (.ofAdd (b.1 U))).trans (congrArg _ (congrArg Multiplicative.ofAdd (b.2 g)))⟩
  let z : SG.X₂.H 0 := Sheaf.H.lerayEdge adj eZ SG.X₂ 0
    ((Sheaf.H.zeroMulEquivSections (pf.obj SG.X₂)).symm bGrp).toAdd
  refine ⟨z, Multiplicative.ofAdd.injective ((Sheaf.H.zeroMulEquivSections SG.X₃).injective
    (Subtype.ext (funext fun W ↦ ?_)))⟩
  have hAtTop : (Sheaf.H.zeroMulEquivSections SG.X₃
        (.ofAdd (((Sheaf.H.zeroMulEquivSections SG.X₃).symm qD).toAdd - yD))).1 (op (u.obj T)) =
      (Sheaf.H.zeroMulEquivSections SG.X₃ (.ofAdd (Sheaf.H.map SG.g 0 z))).1 (op (u.obj T)) := by
    apply (abelianSheafToGrpSheafObjEquiv SG.X₃ (op (u.obj T))).symm.injective
    apply Multiplicative.toAdd.injective
    have hsep := ((isSheaf_iff_isSheaf_of_type J _).mp
      ((sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})).obj
        (pf.obj SG.X₃)).property).isSeparated
    refine (hsep _ (PC.coversTop T)).ext fun V g hg ↦ ?_
    obtain ⟨⟨W₀, ⟨pW⟩⟩, ⟨a⟩⟩ := hg
    let pV : PC.sheaf.obj.obj (op V) := PC.sheaf.obj.map a.op pW
    have hres (x : SG.X₃.H 0) : SG.X₃.obj.map (u.map g).op
        ((abelianSheafToGrpSheafObjEquiv SG.X₃ (op (u.obj T))).symm
          ((Sheaf.H.zeroMulEquivSections SG.X₃ (.ofAdd x)).1 (op (u.obj T)))).toAdd =
        ((abelianSheafToGrpSheafObjEquiv SG.X₃ (op (u.obj V))).symm
          ((Sheaf.H.zeroMulEquivSections SG.X₃ (.ofAdd x)).1 (op (u.obj V)))).toAdd := by
      have hm := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv SG.X₃ (u.map g).op
        ((abelianSheafToGrpSheafObjEquiv SG.X₃ (op (u.obj T))).symm
          ((Sheaf.H.zeroMulEquivSections SG.X₃ (.ofAdd x)).1 (op (u.obj T))))
      rw [MulEquiv.apply_symm_apply] at hm
      have hsec : (((abelianSheafToGrpSheaf K).obj SG.X₃).obj.map (u.map g).op)
          ((Sheaf.H.zeroMulEquivSections SG.X₃ (.ofAdd x)).1 (op (u.obj T))) =
          (Sheaf.H.zeroMulEquivSections SG.X₃ (.ofAdd x)).1 (op (u.obj V)) :=
        (Sheaf.H.zeroMulEquivSections SG.X₃ (.ofAdd x)).2 (u.map g).op
      apply Multiplicative.ofAdd.injective
      apply (abelianSheafToGrpSheafObjEquiv SG.X₃ (op (u.obj V))).injective
      rw [ofAdd_toAdd, MulEquiv.apply_symm_apply, ← hsec, ← hm]
    change SG.X₃.obj.map (u.map g).op _ = SG.X₃.obj.map (u.map g).op _
    rw [hres, hres, sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv,
      GrpCat.sections_mul_val, GrpCat.sections_inv_val, MulEquiv.map_mul, MulEquiv.map_inv,
      toAdd_mul, toAdd_inv, ← sub_eq_add_neg, ofAdd_toAdd, MulEquiv.apply_symm_apply,
      Sheaf.H.zeroMulEquivSections_map, abelianSheafToGrpSheaf_map_toAdd,
      zeroMulEquivSections_lerayEdge u eZ heZ SG.X₂, ofAdd_toAdd, MulEquiv.apply_symm_apply,
      hyD_eq, zeroMulEquivSections_lerayEdge u eZ heZ SG.X₃, Sheaf.H.zeroMulEquivSections_map,
      ofAdd_toAdd, MulEquiv.apply_symm_apply, abelianSheafToGrpSheaf_map_toAdd]
    let γVal : SG.X₃.obj.obj (op (u.obj V)) :=
      γ.hom.app (op V) ((abelianSheafToGrpSheafObjEquiv SF.X₃ (op V)).symm (qC.1 (op V))).toAdd
    change ((abelianSheafToGrpSheafObjEquiv SG.X₃ (op (u.obj V))).symm (qD.1 (op (u.obj V)))).toAdd
        - γVal =
      SG.g.hom.app (op (u.obj V)) ((abelianSheafToGrpSheafObjEquiv (pf.obj SG.X₂) (op V)).symm
          (abelianSheafToGrpSheafObjEquiv (pf.obj SG.X₂) (op V) (.ofAdd (b.1 (op V))))).toAdd
    let pD : PD.sheaf.obj.obj (op (u.obj V)) := τ.hom.app (op V) pV
    let b1 : SG.X₂.obj.obj (op (u.obj V)) :=
      ((abelianSheafToGrpSheafObjEquiv SG.X₂ (op (u.obj V))).symm
        (uD.hom.app (op (u.obj V)) pD)).toAdd
    let b2 : SG.X₂.obj.obj (op (u.obj V)) :=
      β.hom.app (op V) ((abelianSheafToGrpSheafObjEquiv SF.X₂ (op V)).symm
        (uC.hom.app (op V) pV)).toAdd
    have hbV : b.1 (op V) = b1 - b2 := hb (op V) pV
    rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, hbV, map_sub]; congr 1
    · dsimp only [b1]; rw [← hqD (op (u.obj V)) pD]
      exact abelianSheafToGrpSheaf_map_toAdd SG.g (op (u.obj V)) (uD.hom.app (op (u.obj V)) pD)
    · have hγV := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hγ) (op V))
        ((abelianSheafToGrpSheafObjEquiv SF.X₂ (op V)).symm (uC.hom.app (op V) pV)).toAdd
      have hqCV : ((abelianSheafToGrpSheafObjEquiv SF.X₃ (op V)).symm (qC.1 (op V))).toAdd =
          SF.g.hom.app (op V) ((abelianSheafToGrpSheafObjEquiv SF.X₂ (op V)).symm
            (uC.hom.app (op V) pV)).toAdd := by
        rw [← hqC (op V) pV]
        exact abelianSheafToGrpSheaf_map_toAdd SF.g (op V) (uC.hom.app (op V) pV)
      exact (congrArg (γ.hom.app (op V)) hqCV).trans hγV
  have h1 := (Sheaf.H.zeroMulEquivSections SG.X₃
    (.ofAdd (((Sheaf.H.zeroMulEquivSections SG.X₃).symm qD).toAdd - yD))).2 (huT.from W.unop).op
  have h2 := (Sheaf.H.zeroMulEquivSections SG.X₃
    (.ofAdd (Sheaf.H.map SG.g 0 z))).2 (huT.from W.unop).op
  exact h1.symm.trans ((congrArg _ hAtTop).trans h2)

private lemma exists_injective_cokernel_lift {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u})] [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{u} J K)]
    {F : Sheaf J AddCommGrpCat.{u}} {G : Sheaf K AddCommGrpCat.{u}}
    (φ : F ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj G) :
    ∃ (β : (TauCeti.injectiveCokernelSequence F).X₂ ⟶
          (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj
            (TauCeti.injectiveCokernelSequence G).X₂)
      (γ : (TauCeti.injectiveCokernelSequence F).X₃ ⟶
          (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj
            (TauCeti.injectiveCokernelSequence G).X₃)
      (β' : (u.sheafPullback AddCommGrpCat.{u} J K).obj (TauCeti.injectiveCokernelSequence F).X₂ ⟶
          (TauCeti.injectiveCokernelSequence G).X₂)
      (γ' : (u.sheafPullback AddCommGrpCat.{u} J K).obj (TauCeti.injectiveCokernelSequence F).X₃ ⟶
          (TauCeti.injectiveCokernelSequence G).X₃),
      β = (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).homEquiv _ _ β' ∧
      γ = (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).homEquiv _ _ γ' ∧
      (TauCeti.injectiveCokernelSequence F).f ≫ β =
        φ ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map
          (TauCeti.injectiveCokernelSequence G).f ∧
      (TauCeti.injectiveCokernelSequence F).g ≫ γ =
        β ≫ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map
          (TauCeti.injectiveCokernelSequence G).g ∧
      (u.sheafPullback AddCommGrpCat.{u} J K).map (TauCeti.injectiveCokernelSequence F).f ≫ β' =
        ((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).homEquiv _ _).symm φ ≫
          (TauCeti.injectiveCokernelSequence G).f ∧
      (u.sheafPullback AddCommGrpCat.{u} J K).map (TauCeti.injectiveCokernelSequence F).g ≫ γ' =
        β' ≫ (TauCeti.injectiveCokernelSequence G).g := by
  let pf := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let pb := u.sheafPullback AddCommGrpCat.{u} J K
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
  let SF := TauCeti.injectiveCokernelSequence F
  let hSF := TauCeti.injectiveCokernelSequence_shortExact F
  let SG := TauCeti.injectiveCokernelSequence G
  have : Injective (pf.obj SG.X₂) := ⟨fun {A B} g i hi ↦
    ⟨adj.homEquiv _ _ (Injective.factorThru ((adj.homEquiv _ _).symm g) (pb.map i)),
      (adj.homEquiv _ _).symm.injective (by
        rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
          Injective.comp_factorThru])⟩⟩
  have := hSF.mono_f
  let β : SF.X₂ ⟶ pf.obj SG.X₂ := Injective.factorThru (φ ≫ pf.map SG.f) SF.f
  have hβ : SF.f ≫ β = φ ≫ pf.map SG.f := Injective.comp_factorThru _ _
  let φ' : pb.obj F ⟶ G := (adj.homEquiv F G).symm φ
  let β' : pb.obj SF.X₂ ⟶ SG.X₂ := (adj.homEquiv _ _).symm β
  have hβ' : pb.map SF.f ≫ β' = φ' ≫ SG.f := (adj.homEquiv _ _).injective <| by
    dsimp only [β', φ']
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hβ]
  have hSFpb := hSF.map_of_exact pb; have := hSFpb.epi_g
  let γ' : pb.obj SF.X₃ ⟶ SG.X₃ := hSFpb.exact.desc (β' ≫ SG.g) (by
    change pb.map SF.f ≫ β' ≫ SG.g = 0
    rw [← Category.assoc, hβ', Category.assoc, SG.zero, comp_zero])
  have hγ' : pb.map SF.g ≫ γ' = β' ≫ SG.g := hSFpb.exact.g_desc _ _
  let γ : SF.X₃ ⟶ pf.obj SG.X₃ := adj.homEquiv _ _ γ'
  have hγ : SF.g ≫ γ = β ≫ pf.map SG.g := (adj.homEquiv _ _).symm.injective <| by
    dsimp only [γ, β']
    rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
      Equiv.symm_apply_apply, hγ']
  exact ⟨β, γ, β', γ', (Equiv.apply_symm_apply _ β).symm, rfl, hβ, hγ, hβ', hγ'⟩

private lemma lerayEdge_map_eq_map_pullback {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{u} J K)]
    (eZ : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
      (u.sheafPullback AddCommGrpCat.{u} J K).obj
        ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift ℤ))))
    {A : Sheaf J AddCommGrpCat.{u}} {B : Sheaf K AddCommGrpCat.{u}}
    (γ' : (u.sheafPullback AddCommGrpCat.{u} J K).obj A ⟶ B)
    (γ : A ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj B)
    (hγ : γ = (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K).homEquiv A B γ')
    (q : ℕ) (x : A.H q) :
    Sheaf.H.map γ' q (Sheaf.H.pullback (u.sheafPullback AddCommGrpCat.{u} J K) eZ A q x) =
      Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K) eZ B q
        (Sheaf.H.map γ q x) := by
  let pf := u.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let pb := u.sheafPullback AddCommGrpCat.{u} J K
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
  let ε : pb.obj (pf.obj B) ⟶ B := adj.counit.app B
  have h1 := Sheaf.H.lerayEdge_apply adj eZ (Sheaf.H.map γ q x)
  have h2 := Sheaf.H.pullback_naturality pb eZ γ x
  have hγc : pb.map γ ≫ ε = γ' := (adj.homEquiv _ _).injective <| by
    change adj.homEquiv _ _ (pb.map γ ≫ adj.counit.app B) = _
    rw [adj.homEquiv_naturality_left]; dsimp only [Functor.id_obj]
    rw [Adjunction.homEquiv_unit, adj.right_triangle_components, Category.comp_id]; exact hγ
  have h3 := Sheaf.H.map_comp_apply (pb.map γ) ε (Sheaf.H.pullback pb eZ A q x)
  exact (congrArg (fun ψ ↦ Sheaf.H.map ψ q _) hγc.symm).trans
    (h3.trans ((congrArg (Sheaf.H.map ε q) h2.symm).trans h1.symm))

private lemma exists_lift_and_quotient_section {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [J.HasSheafCompose (CategoryTheory.forget GrpCat.{u})]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u})} (hS : S.ShortExact) [Injective S.X₂]
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj S.X₁)) :
    ∃ (uP : P.sheaf ⟶ (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf J).obj S.X₂)).sheaf)
      (q : ((sheafCompose J (CategoryTheory.forget GrpCat.{u})).obj
        ((abelianSheafToGrpSheaf J).obj S.X₃)).obj.sections),
      (∀ U a p, uP.hom.app U (a • p) =
        ((abelianSheafToGrpSheaf J).map S.f).hom.app U a • uP.hom.app U p) ∧
      (∀ U p, (uP ≫ (sheafCompose J (CategoryTheory.forget GrpCat.{u})).map
        ((abelianSheafToGrpSheaf J).map S.g)).hom.app U p = q.1 U) := by
  obtain ⟨uP, huP⟩ := P.exists_hom_smul_eq_of_injective S.f
  obtain ⟨q, hq⟩ := P.exists_sections_eq_of_smul_invariant
    (uP ≫ (sheafCompose J (CategoryTheory.forget GrpCat.{u})).map
      ((abelianSheafToGrpSheaf J).map S.g)) fun U a p ↦ by
    change ((abelianSheafToGrpSheaf J).map S.g).hom.app U (uP.hom.app U (a • p)) = _
    let uVal : ((abelianSheafToGrpSheaf J).obj S.X₂).obj.obj U := uP.hom.app U p
    have hmul : (uP.hom.app U (a • p) : ((abelianSheafToGrpSheaf J).obj S.X₂).obj.obj U) =
        ((abelianSheafToGrpSheaf J).map S.f).hom.app U a * uVal := huP U a p
    rw [hmul, map_mul, hS.isGroupExtension.app_app_eq_one, one_mul]; rfl
  exact ⟨uP, q, huP, hq⟩

/-- Equivariant torsor maps commute with `NonabelianH1.equivSheafH` and the Leray edge map. -/
theorem equivSheafH_lerayEdge_of_equivariant {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    [GrothendieckTopology.WEqualsLocallyBijective J AddCommGrpCat.{u}]
    [GrothendieckTopology.WEqualsLocallyBijective K AddCommGrpCat.{u}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u})] [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]
    [GrothendieckTopology.HasSheafCompose J (CategoryTheory.forget AddCommGrpCat.{u})]
    [GrothendieckTopology.HasSheafCompose J (CategoryTheory.forget GrpCat.{u})]
    [GrothendieckTopology.HasSheafCompose K (CategoryTheory.forget GrpCat.{u})]
    (u : C ⥤ D) [u.IsContinuous J K]
    [(u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsRightAdjoint]
    [PreservesFiniteLimits (u.sheafPullback AddCommGrpCat.{u} J K)]
    (eZ : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
      (u.sheafPullback AddCommGrpCat.{u} J K).obj
        ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift ℤ))))
    (heZ : u.sheafPullbackConstantSheafHom AddCommGrpCat.{u} J K (.of (ULift ℤ)) ≫ eZ = 𝟙 _)
    {T : C} (huT : IsTerminal (u.obj T))
    {F : Sheaf J AddCommGrpCat.{u}} {G : Sheaf K AddCommGrpCat.{u}}
    (φ : F ⟶ (u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj G)
    (PC : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj F))
    (PD : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj G))
    (τ : PC.sheaf ⟶ (u.sheafPushforwardContinuous (Type u) J K).obj PD.sheaf)
    (hτ : ∀ (U : Cᵒᵖ) (a : F.obj.obj U) (p : PC.sheaf.obj.obj U),
      let q : PD.sheaf.obj.obj (op (u.obj U.unop)) := τ.hom.app U p
      let q' : PD.sheaf.obj.obj (op (u.obj U.unop)) :=
        τ.hom.app U (abelianSheafToGrpSheafObjEquiv F U (.ofAdd a) • p)
      q' = abelianSheafToGrpSheafObjEquiv G (op (u.obj U.unop)) (.ofAdd (φ.hom.app U a)) • q) :
    Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K) eZ G 1
      (Sheaf.H.map φ 1 (Sheaf.NonabelianH1.equivSheafH F (Sheaf.NonabelianH1.mk PC))) =
      Sheaf.NonabelianH1.equivSheafH G (Sheaf.NonabelianH1.mk PD) := by
  let pb := u.sheafPullback AddCommGrpCat.{u} J K
  let adj := u.sheafAdjunctionContinuous AddCommGrpCat.{u} J K
  let φ' : pb.obj F ⟶ G := (adj.homEquiv F G).symm φ
  have hLHS : Sheaf.H.lerayEdge adj eZ G 1
      (Sheaf.H.map φ 1 (Sheaf.NonabelianH1.equivSheafH F (Sheaf.NonabelianH1.mk PC))) =
      Sheaf.H.map φ' 1 (Sheaf.H.pullback pb eZ F 1
        (Sheaf.NonabelianH1.equivSheafH F (Sheaf.NonabelianH1.mk PC))) :=
    (lerayEdge_map_eq_map_pullback u eZ φ' φ (Equiv.apply_symm_apply _ φ).symm 1 _).symm
  let SF := TauCeti.injectiveCokernelSequence F
  let hSF := TauCeti.injectiveCokernelSequence_shortExact F
  let SG := TauCeti.injectiveCokernelSequence G
  let hSG := TauCeti.injectiveCokernelSequence_shortExact G
  obtain ⟨β, γ, β', γ', -, hγ_eq, hβ, hγ, hβ', hγ'⟩ := exists_injective_cokernel_lift u φ
  obtain ⟨uC, qC, huC, hqC⟩ := exists_lift_and_quotient_section hSF PC
  obtain ⟨uD, qD, huD, hqD⟩ := exists_lift_and_quotient_section hSG PD
  let xC : SF.X₃.H 0 := ((Sheaf.H.zeroMulEquivSections SF.X₃).symm qC).toAdd
  let xD : SG.X₃.H 0 := ((Sheaf.H.zeroMulEquivSections SG.X₃).symm qD).toAdd
  have hPC : Sheaf.NonabelianH1.equivSheafH F (Sheaf.NonabelianH1.mk PC) =
      Sheaf.H.δ hSF 0 1 rfl xC :=
    (congrArg (Sheaf.NonabelianH1.equivSheafH F)
      (mk_eq_connecting_of_lift hSF PC uC huC qC hqC)).trans
      (Sheaf.NonabelianH1.equivSheafH_connecting hSF qC)
  have hPD : Sheaf.NonabelianH1.equivSheafH G (Sheaf.NonabelianH1.mk PD) =
      Sheaf.H.δ hSG 0 1 rfl xD :=
    (congrArg (Sheaf.NonabelianH1.equivSheafH G)
      (mk_eq_connecting_of_lift hSG PD uD huD qD hqD)).trans
      (Sheaf.NonabelianH1.equivSheafH_connecting hSG qD)
  let ψ : SF.map pb ⟶ SG :=
    { τ₁ := φ', τ₂ := β', τ₃ := γ', comm₁₂ := hβ'.symm, comm₂₃ := hγ'.symm }
  have hδ : Sheaf.H.map φ' 1 (Sheaf.H.pullback pb eZ F 1 (Sheaf.H.δ hSF 0 1 rfl xC)) =
      Sheaf.H.δ hSG 0 1 rfl (Sheaf.H.map γ' 0 (Sheaf.H.pullback pb eZ SF.X₃ 0 xC)) :=
    Sheaf.H.map_pullback_δ pb eZ hSF hSG ψ 0 1 rfl xC
  obtain ⟨b, hb⟩ := exists_leray_diff_section u SF.f SG.f φ β hβ PC PD τ hτ uC huC uD huD
  let yD : SG.X₃.H 0 := Sheaf.H.map γ' 0 (Sheaf.H.pullback pb eZ SF.X₃ 0 xC)
  have hyD_eq : yD = Sheaf.H.lerayEdge adj eZ SG.X₃ 0 (Sheaf.H.map γ 0 xC) :=
    lerayEdge_map_eq_map_pullback u eZ γ' γ hγ_eq 0 xC
  obtain ⟨z, hz⟩ := equivSheafH_lerayEdge_diff_eq u eZ heZ huT β γ hγ PC PD τ uC uD qC hqC qD hqD
    b hb yD hyD_eq
  have hzero_δ : Sheaf.H.δ hSG 0 1 rfl (xD - yD) = 0 := by
    rw [hz]; exact ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₃' hSG 0 1 rfl) _).mpr ⟨z, rfl⟩
  have heq : Sheaf.H.δ hSG 0 1 rfl yD = Sheaf.H.δ hSG 0 1 rfl xD := by
    rw [map_sub, sub_eq_zero] at hzero_δ; exact hzero_δ.symm
  exact hLHS.trans ((congrArg (fun a ↦ Sheaf.H.map φ' 1 (Sheaf.H.pullback pb eZ F 1 a)) hPC).trans
    (hδ.trans (heq.trans hPD.symm)))

end EquivSheafHLerayEdge

/-! ### 3. Zariski $\mathbb{G}_m$-Torsor of a Line Bundle and First Chern Class $c_1$ -/

section ZariskiLineBundleTorsor

/-- Underlying unit of a section of `zariskiGm X` in `GrpCat`, identified with `Γ(X, U)ˣ`. -/
@[expose] def zariskiGmToUnit {X : Scheme.{u}} (U : X.Opens) :
    ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj (zariskiGm X)).obj.obj (op U) ≃*
      Γ(X, U)ˣ :=
  ((abelianSheafToGrpSheafObjEquiv (zariskiGm X) (op U)).symm.trans
    (MulEquiv.mk (Multiplicative.toAdd.trans Additive.toMul :
      Multiplicative (Additive Γ(U.toScheme, ⊤)ˣ) ≃ Γ(U.toScheme, ⊤)ˣ) (fun _ _ ↦ rfl))).trans
    (Units.mapEquiv U.topIso.commRingCatIsoToRingEquiv.toMulEquiv)

lemma zariskiGmToUnit_ofAdd {X : Scheme.{u}} (U : X.Opens) (a : (zariskiGm X).obj.obj (op U)) :
    (zariskiGmToUnit U (abelianSheafToGrpSheafObjEquiv (zariskiGm X) (op U) (.ofAdd a))).val =
      U.topIso.hom a.toMul.val := by
  dsimp only [zariskiGmToUnit]
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl

private lemma zariskiGmToUnit_map {X : Scheme.{u}} {U V : X.Opens} (i : V ⟶ U)
    (g : ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj
      (zariskiGm X)).obj.obj (op U)) :
    (zariskiGmToUnit V (((abelianSheafToGrpSheaf _).obj (zariskiGm X)).obj.map i.op g)).val =
      X.presheaf.map i.op (zariskiGmToUnit U g).val := by
  have h : (X.homOfLE i.le).appTop ≫ V.topIso.hom = U.topIso.hom ≫ X.presheaf.map i.op := by
    rw [X.homOfLE_appTop i.le, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
    exact (X.presheaf.map_comp _ _).symm.trans
      ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _))
  have hmap := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (zariskiGm X) i.op
    ((abelianSheafToGrpSheafObjEquiv (zariskiGm X) (op U)).symm g)
  rw [MulEquiv.apply_symm_apply] at hmap; rw [hmap]; dsimp only [zariskiGmToUnit]
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom h
    ((Additive.toMul (((abelianSheafToGrpSheafObjEquiv (zariskiGm X) (op U)).symm g).toAdd)) :
      Γ(U.toScheme, ⊤)ˣ).val

/-- Subfunctor of everywhere-nonvanishing sections of an invertible sheaf $L$ on $X$. -/
@[expose] def lineBundleNonvanishingSubfunctor {X : Scheme.{u}} (L : InvertibleSheaf X) :
    Subfunctor (L.obj.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) where
  obj U := { s : Γ(L.obj, U.unop) | L.obj.nonvanishingLocus s = U.unop }
  map {U V} i s hs := by
    change L.obj.nonvanishingLocus (L.obj.presheaf.map i s) = V.unop
    exact (Scheme.Modules.nonvanishingLocus_map i.unop s).trans
      (by rw [hs, inf_eq_left.mpr i.unop.le])

/-- The Zariski $\mathbb{G}_m$-torsor of nowhere-vanishing local sections of a line bundle $L$. -/
@[expose] def lineBundleZariskiTorsor {X : Scheme.{u}} (L : InvertibleSheaf X) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj (zariskiGm X)) where
  sheaf :=
    { obj := (lineBundleNonvanishingSubfunctor L).toFunctor
      property := by
        have hL : Presieve.IsSheaf (Opens.grothendieckTopology X)
            (L.obj.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
          (isSheaf_iff_isSheaf_of_type _ _).mp
            ((sheafCompose _ (CategoryTheory.forget AddCommGrpCat.{u})).obj
              ⟨L.obj.presheaf, L.obj.isSheaf⟩).property
        rw [isSheaf_iff_isSheaf_of_type, (lineBundleNonvanishingSubfunctor L).isSheaf_iff hL]
        intro U s hs
        refine le_antisymm (L.obj.nonvanishingLocus_le s) fun x hx ↦ ?_
        obtain ⟨V, i, hV, hxV⟩ := hs x hx
        have hVeq : L.obj.nonvanishingLocus (L.obj.presheaf.map i.op s) = V := hV
        rw [Scheme.Modules.nonvanishingLocus_map] at hVeq; exact (hVeq.symm ▸ hxV).2 }
  mulAction U :=
    { smul g p := let s : Γ(L.obj, U.unop) := p.1
        ⟨(zariskiGmToUnit U.unop g).val • s, by
          change L.obj.nonvanishingLocus ((zariskiGmToUnit U.unop g).val • s) = U.unop
          rw [Scheme.Modules.nonvanishingLocus_smul, p.2,
            X.basicOpen_of_isUnit (zariskiGmToUnit U.unop g).isUnit, inf_idem]⟩
      one_smul p := Subtype.ext (by
        let s : Γ(L.obj, U.unop) := p.1; change (zariskiGmToUnit U.unop 1).val • s = s; simp)
      mul_smul g₁ g₂ p := Subtype.ext (by
        let s : Γ(L.obj, U.unop) := p.1
        change (zariskiGmToUnit U.unop (g₁ * g₂)).val • s =
          (zariskiGmToUnit U.unop g₁).val • (zariskiGmToUnit U.unop g₂).val • s
        simp [mul_smul]) }
  map_smul U V i g p := Subtype.ext (by
    let s : Γ(L.obj, U.unop) := p.1
    change L.obj.presheaf.map i.unop.op ((zariskiGmToUnit U.unop g).val • s) = _
    rw [L.obj.map_smul, ← zariskiGmToUnit_map i.unop g]; rfl)
  coversTop U := fun x hx ↦ by
    obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    refine ⟨U ⊓ V, homOfLE inf_le_left,
      ⟨⟨U ⊓ V, ⟨⟨L.obj.presheaf.map (homOfLE inf_le_right).op
          (Scheme.Modules.trivializationGenerator L.obj t), by
        change L.obj.nonvanishingLocus _ = U ⊓ V
        rw [Scheme.Modules.nonvanishingLocus_map,
          Scheme.Modules.nonvanishingLocus_trivializationGenerator]
        exact inf_eq_left.mpr inf_le_right⟩⟩⟩, ⟨𝟙 _⟩⟩, ⟨hx, hxV⟩⟩
  bijective U := by
    refine ⟨fun ⟨g₁, p₁⟩ ⟨g₂, p₂⟩ h ↦ ?_, fun ⟨p₂, p₁⟩ ↦ ?_⟩
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
      exact Prod.ext ((zariskiGmToUnit U.unop).injective (Units.ext
        (Scheme.Modules.injective_smul_of_le_nonvanishingLocus p₁.2.symm.le
          (congrArg Subtype.val h1)))) rfl
    · obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus p₁.2.symm.le p₂.1
      obtain ⟨r', hr'⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus p₂.2.symm.le p₁.1
      let s₁ : Γ(L.obj, U.unop) := p₁.1; let s₂ : Γ(L.obj, U.unop) := p₂.1
      have hr₁ : r • s₁ = s₂ := hr; have hr₂ : r' • s₂ = s₁ := hr'
      have hrr' : r' * r = 1 := Scheme.Modules.injective_smul_of_le_nonvanishingLocus p₁.2.symm.le
        (show (r' * r) • s₁ = (1 : Γ(X, U.unop)) • s₁ by rw [mul_smul, hr₁, hr₂, one_smul])
      let u : Γ(X, U.unop)ˣ := Units.mkOfMulEqOne r r' (by rw [mul_comm, hrr'])
      refine ⟨((zariskiGmToUnit U.unop).symm u, p₁), Prod.ext (Subtype.ext ?_) rfl⟩
      change (zariskiGmToUnit U.unop ((zariskiGmToUnit U.unop).symm u)).val • s₁ = s₂
      rw [MulEquiv.apply_symm_apply]; exact hr₁

/-- Isomorphic line bundles have isomorphic Zariski $\mathbb{G}_m$-torsors. -/
def lineBundleZariskiTorsorMapIso {X : Scheme.{u}} {L K : InvertibleSheaf X}
    (e : L.obj ≅ K.obj) : lineBundleZariskiTorsor L ≅ lineBundleZariskiTorsor K :=
  asIso
    { hom := ObjectProperty.homMk
        { app U := ↾fun p ↦ ⟨e.hom.app U.unop p.1,
            (Scheme.Modules.nonvanishingLocus_hom_app e p.1).trans p.2⟩
          naturality U V i := by
            ext p; apply Subtype.ext
            change e.hom.app V.unop (L.obj.presheaf.map i p.1) =
              K.obj.presheaf.map i (e.hom.app U.unop p.1)
            simpa only [Scheme.Modules.mapPresheaf_app, unop_op] using
              e.hom.mapPresheaf.naturality_apply i p.1 }
      map_smul U g p := Subtype.ext (Scheme.Modules.Hom.app_smul e.hom _ _) }

private def prodTypeSheaf {X : Scheme.{u}}
    (P Q : Sheaf (Opens.grothendieckTopology X) (Type u)) :
    Sheaf (Opens.grothendieckTopology X) (Type u) where
  obj := { obj U := P.obj.obj U × Q.obj.obj U
           map i := ↾fun p ↦ (P.obj.map i p.1, Q.obj.map i p.2) }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]; intro U R hR x hx
    obtain ⟨s₁, hs₁, hu₁⟩ := ((isSheaf_iff_isSheaf_of_type _ _).mp P.property) R hR
      (fun V f hf ↦ (x f hf).1) (fun _ _ _ _ _ _ _ _ _ w ↦ congrArg Prod.fst (hx _ _ _ _ w))
    obtain ⟨s₂, hs₂, hu₂⟩ := ((isSheaf_iff_isSheaf_of_type _ _).mp Q.property) R hR
      (fun V f hf ↦ (x f hf).2) (fun _ _ _ _ _ _ _ _ _ w ↦ congrArg Prod.snd (hx _ _ _ _ w))
    exact ⟨(s₁, s₂), fun V f hf ↦ Prod.ext (hs₁ f hf) (hs₂ f hf),
      fun t ht ↦ Prod.ext (hu₁ t.1 fun V f hf ↦ congrArg Prod.fst (ht f hf))
        (hu₂ t.2 fun V f hf ↦ congrArg Prod.snd (ht f hf))⟩

private def biprodGrpSheafEquiv {X : Scheme.{u}}
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : X.Opensᵒᵖ) :
    ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj (G ⊞ G)).obj.obj U ≃*
      ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj G).obj.obj U ×
        ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj G).obj.obj U where
  toFun g := (((abelianSheafToGrpSheaf _).map (biprod.fst : G ⊞ G ⟶ G)).hom.app U g,
    ((abelianSheafToGrpSheaf _).map (biprod.snd : G ⊞ G ⟶ G)).hom.app U g)
  invFun uv := abelianSheafToGrpSheafObjEquiv (G ⊞ G) U (.ofAdd
    ((biprod.inl : G ⟶ G ⊞ G).hom.app U ((abelianSheafToGrpSheafObjEquiv G U).symm uv.1).toAdd +
      (biprod.inr : G ⟶ G ⊞ G).hom.app U ((abelianSheafToGrpSheafObjEquiv G U).symm uv.2).toAdd))
  left_inv g := by
    apply (abelianSheafToGrpSheafObjEquiv (G ⊞ G) U).symm.injective
    apply Multiplicative.toAdd.injective
    rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, abelianSheafToGrpSheaf_map_toAdd,
      abelianSheafToGrpSheaf_map_toAdd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (·.hom) (biprod.total (X := G) (Y := G))) U)
      ((abelianSheafToGrpSheafObjEquiv (G ⊞ G) U).symm g).toAdd
  right_inv := fun ⟨u, v⟩ ↦ by
    let u' := ((abelianSheafToGrpSheafObjEquiv G U).symm u).toAdd
    let v' := ((abelianSheafToGrpSheafObjEquiv G U).symm v).toAdd
    have h11 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (·.hom) (biprod.inl_fst (X := G) (Y := G))) U) u'
    have h21 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (·.hom) (biprod.inr_fst (X := G) (Y := G))) U) v'
    have h12 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (·.hom) (biprod.inl_snd (X := G) (Y := G))) U) u'
    have h22 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (·.hom) (biprod.inr_snd (X := G) (Y := G))) U) v'
    refine Prod.ext
      ((abelianSheafToGrpSheafObjEquiv G U).symm.injective (Multiplicative.toAdd.injective <| by
        rw [abelianSheafToGrpSheaf_map_toAdd, MulEquiv.symm_apply_apply, toAdd_ofAdd, map_add]
        change ((biprod.inl : G ⟶ G ⊞ G) ≫ biprod.fst).hom.app U u' +
          ((biprod.inr : G ⟶ G ⊞ G) ≫ biprod.fst).hom.app U v' = u'; rw [h11, h21]; simp))
      ((abelianSheafToGrpSheafObjEquiv G U).symm.injective (Multiplicative.toAdd.injective <| by
        rw [abelianSheafToGrpSheaf_map_toAdd, MulEquiv.symm_apply_apply, toAdd_ofAdd, map_add]
        change ((biprod.inl : G ⟶ G ⊞ G) ≫ biprod.snd).hom.app U u' +
          ((biprod.inr : G ⟶ G ⊞ G) ≫ biprod.snd).hom.app U v' = v'; rw [h12, h22]; simp))
  map_mul' g₁ g₂ := Prod.ext (map_mul _ g₁ g₂) (map_mul _ g₁ g₂)

@[instance_reducible]
private def prodTorsorMulAction {X : Scheme.{u}}
    {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (P Q : Sheaf.Torsor ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj G))
    (U : X.Opensᵒᵖ) :
    MulAction
      (((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj (G ⊞ G)).obj.obj U)
      ((prodTypeSheaf P.sheaf Q.sheaf).obj.obj U) where
  smul g p := (((abelianSheafToGrpSheaf _).map (biprod.fst : G ⊞ G ⟶ G)).hom.app U g • p.1,
    ((abelianSheafToGrpSheaf _).map (biprod.snd : G ⊞ G ⟶ G)).hom.app U g • p.2)
  one_smul p := Prod.ext (by change _ • p.1 = p.1; simp) (by change _ • p.2 = p.2; simp)
  mul_smul _ _ p := Prod.ext (by change _ • p.1 = _ • _ • p.1; rw [map_mul, mul_smul])
    (by change _ • p.2 = _ • _ • p.2; rw [map_mul, mul_smul])

private def prodTorsor {X : Scheme.{u}} {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (P Q : Sheaf.Torsor ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj G)) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj (G ⊞ G)) where
  sheaf := prodTypeSheaf P.sheaf Q.sheaf
  mulAction := prodTorsorMulAction P Q
  map_smul U V f g p := Prod.ext
    ((P.map_smul f _ p.1).trans (congrArg (· • P.sheaf.obj.map f p.1)
      (NatTrans.naturality_apply (((abelianSheafToGrpSheaf _).map
        (biprod.fst : G ⊞ G ⟶ G)).hom) f g).symm))
    ((Q.map_smul f _ p.2).trans (congrArg (· • Q.sheaf.obj.map f p.2)
      (NatTrans.naturality_apply (((abelianSheafToGrpSheaf _).map
        (biprod.snd : G ⊞ G ⟶ G)).hom) f g).symm))
  coversTop U := (Opens.grothendieckTopology X).transitive (P.coversTop U) _ fun V f hf ↦ by
    obtain ⟨⟨W₁, ⟨p₁⟩⟩, ⟨a₁⟩⟩ := hf
    refine (Opens.grothendieckTopology X).superset_covering ?_ (Q.coversTop V)
    rintro Z g ⟨⟨W₂, ⟨p₂⟩⟩, ⟨a₂⟩⟩
    exact ⟨⟨Z, ⟨(P.sheaf.obj.map (g ≫ a₁).op p₁, Q.sheaf.obj.map a₂.op p₂)⟩⟩, ⟨𝟙 Z⟩⟩
  bijective U := by
    let _ := prodTorsorMulAction P Q U
    refine ⟨fun ⟨g₁, p₁, q₁⟩ ⟨g₂, p₂, q₂⟩ h ↦ ?_, fun ⟨⟨p₂, q₂⟩, ⟨p₁, q₁⟩⟩ ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
      exact Prod.ext ((biprodGrpSheafEquiv G U).injective (Prod.ext
        (P.smul_left_injective p₁ (congrArg Prod.fst h1))
        (Q.smul_left_injective q₁ (congrArg Prod.snd h1)))) rfl
    · obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq
        (((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj G).obj.obj U) p₁ p₂
      obtain ⟨g₂, hg₂⟩ := MulAction.exists_smul_eq
        (((abelianSheafToGrpSheaf (Opens.grothendieckTopology X)).obj G).obj.obj U) q₁ q₂
      have hf := congrArg Prod.fst ((biprodGrpSheafEquiv G U).apply_symm_apply (g₁, g₂))
      have hs := congrArg Prod.snd ((biprodGrpSheafEquiv G U).apply_symm_apply (g₁, g₂))
      exact ⟨((biprodGrpSheafEquiv G U).symm (g₁, g₂), (p₁, q₁)),
        Prod.ext (Prod.ext ((congrArg (· • p₁) hf).trans hg₁)
          ((congrArg (· • q₁) hs).trans hg₂)) rfl⟩

/-- Canonical homomorphism $\mathrm{Pic}(X) \to H^1_{\mathrm{Zar}}(X, \mathbb{G}_m)$. -/
def lineBundleToZariskiGmH1 (X : Scheme.{u}) :
    Additive (LineBundleClass X) →+ (zariskiGm X).H 1 where
  toFun a := LineBundleClass.lift (fun L ↦ Sheaf.NonabelianH1.equivSheafH (zariskiGm X)
      (Sheaf.NonabelianH1.mk (lineBundleZariskiTorsor L)))
    (fun _ _ ⟨e⟩ ↦ congrArg (Sheaf.NonabelianH1.equivSheafH (zariskiGm X))
      (Sheaf.NonabelianH1.mk_eq_mk_iff.mpr ⟨lineBundleZariskiTorsorMapIso e⟩)) a.toMul
  map_zero' := by
    change LineBundleClass.lift _ _ (1 : LineBundleClass X) = 0
    rw [← LineBundleClass.mk_trivial, LineBundleClass.lift_mk,
      Sheaf.NonabelianH1.equivSheafH_eq_zero_iff, Sheaf.NonabelianH1.mk_eq_one_iff]
    let e := InvertibleSheaf.trivialObjIsoUnit X
    refine ⟨fun U ↦ ⟨e.inv.app U.unop (show Γ(SheafOfModules.unit X.ringCatSheaf, U.unop) from
        (1 : Γ(X, U.unop))), (Scheme.Modules.nonvanishingLocus_hom_app e.symm _).trans
        ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, U.unop))).trans X.basicOpen_one)⟩,
      fun {U V} i ↦ Subtype.ext ?_⟩
    have hone : (𝟙_ X.Modules).presheaf.map i
        (show Γ(𝟙_ X.Modules, U.unop) from (1 : Γ(X, U.unop))) = (1 : Γ(X, V.unop)) :=
      map_one (X.presheaf.map i).hom
    change (InvertibleSheaf.trivial X).obj.presheaf.map i
        (e.inv.app U.unop (show Γ(𝟙_ X.Modules, U.unop) from (1 : Γ(X, U.unop)))) =
      e.inv.app V.unop (show Γ(𝟙_ X.Modules, V.unop) from (1 : Γ(X, V.unop)))
    rw [← hone]
    simpa only [Scheme.Modules.mapPresheaf_app, unop_op] using
      (e.inv.mapPresheaf.naturality_apply i
        (show Γ(𝟙_ X.Modules, U.unop) from (1 : Γ(X, U.unop)))).symm
  map_add' a b := by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a.toMul
    obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective b.toMul
    change LineBundleClass.lift _ _ (LineBundleClass.mk L * LineBundleClass.mk K) =
      LineBundleClass.lift _ _ (LineBundleClass.mk L) +
      LineBundleClass.lift _ _ (LineBundleClass.mk K)
    rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.lift_mk, LineBundleClass.lift_mk,
      LineBundleClass.lift_mk]
    let PL := lineBundleZariskiTorsor L; let PK := lineBundleZariskiTorsor K
    let G := zariskiGm X; let G2 := G ⊞ G
    let pr₁ : G2 ⟶ G := biprod.fst; let pr₂ : G2 ⟶ G := biprod.snd
    let addMap : G2 ⟶ G := biprod.desc (𝟙 G) (𝟙 G)
    have hadd : addMap = pr₁ + pr₂ := by apply biprod.hom_ext' <;> simp [addMap, pr₁, pr₂]
    let P2 := prodTorsor PL PK
    let z : G2.H 1 := Sheaf.NonabelianH1.equivSheafH G2 (Sheaf.NonabelianH1.mk P2)
    have h1 : Sheaf.H.map pr₁ 1 z =
        Sheaf.NonabelianH1.equivSheafH G (Sheaf.NonabelianH1.mk PL) := by
      rw [← Sheaf.NonabelianH1.equivSheafH_map pr₁]; congr 1
      exact Sheaf.NonabelianH1.map_mk_eq_mk
        (ObjectProperty.homMk { app _ := ↾Prod.fst, naturality _ _ _ := rfl }) fun _ _ _ ↦ rfl
    have h2 : Sheaf.H.map pr₂ 1 z =
        Sheaf.NonabelianH1.equivSheafH G (Sheaf.NonabelianH1.mk PK) := by
      rw [← Sheaf.NonabelianH1.equivSheafH_map pr₂]; congr 1
      exact Sheaf.NonabelianH1.map_mk_eq_mk
        (ObjectProperty.homMk { app _ := ↾Prod.snd, naturality _ _ _ := rfl }) fun _ _ _ ↦ rfl
    have h3 : Sheaf.H.map addMap 1 z = Sheaf.NonabelianH1.equivSheafH G
        (Sheaf.NonabelianH1.mk (lineBundleZariskiTorsor (InvertibleSheaf.tensorProduct L K))) := by
      rw [← Sheaf.NonabelianH1.equivSheafH_map addMap]; congr 1
      have : SheafOfModules.isInvertible X (L.obj ⊗ K.obj) :=
        (SheafOfModules.isInvertible X).prop_of_iso (InvertibleSheaf.tensorProductObjIso L K)
          (InvertibleSheaf.tensorProduct L K).property
      let τ : P2.sheaf ⟶ (lineBundleZariskiTorsor (InvertibleSheaf.tensorProduct L K)).sheaf :=
        ObjectProperty.homMk
        { app U := ↾fun pq ↦
            let U' : X.Opens := U.unop
            let p : (lineBundleZariskiTorsor L).sheaf.obj.obj U := pq.1
            let q : (lineBundleZariskiTorsor K).sheaf.obj.obj U := pq.2
            let s₁ : Γ(L.obj, U') := p.1; let s₂ : Γ(K.obj, U') := q.1
            ⟨(InvertibleSheaf.tensorProductObjIso L K).inv.app U'
              (Scheme.Modules.tmulRight L.obj s₂ s₁), by
              change (InvertibleSheaf.tensorProduct L K).obj.nonvanishingLocus
                ((InvertibleSheaf.tensorProductObjIso L K).symm.hom.app U'
                  (Scheme.Modules.tmulRight L.obj s₂ s₁)) = U'
              rw [Scheme.Modules.nonvanishingLocus_hom_app
                (InvertibleSheaf.tensorProductObjIso L K).symm]
              refine le_antisymm ((L.obj ⊗ K.obj).nonvanishingLocus_le _)
                ((Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 U')).mpr fun W j ↦ ?_)
              have hW1 : Function.Bijective fun r : Γ(X, W) ↦ r • L.obj.presheaf.map j.op s₁ := by
                simpa using (Scheme.Modules.le_nonvanishingLocus_iff s₁ (𝟙 U')).mp p.2.symm.le W j
              have hW2 := Scheme.Modules.bijective_tmulRight L.obj (K.obj.presheaf.map j.op s₂)
                fun W' k ↦ by
                  simpa [Category.comp_id, Functor.map_comp] using
                    (Scheme.Modules.le_nonvanishingLocus_iff s₂ (𝟙 U')).mp q.2.symm.le W' (k ≫ j)
              have hEq : (fun r : Γ(X, W) ↦ r • (L.obj ⊗ K.obj).presheaf.map (j ≫ 𝟙 U').op
                  (Scheme.Modules.tmulRight L.obj s₂ s₁)) =
                  Scheme.Modules.tmulRight L.obj (K.obj.presheaf.map j.op s₂) ∘
                    (fun r : Γ(X, W) ↦ r • L.obj.presheaf.map j.op s₁) := funext fun r ↦ by
                rw [Category.comp_id, Scheme.Modules.map_tmulRight]; simp
              exact hEq ▸ hW2.comp hW1⟩
          naturality U V i := by
            ext ⟨p, q⟩; apply Subtype.ext
            let s₁ : Γ(L.obj, U.unop) := p.1; let s₂ : Γ(K.obj, U.unop) := q.1
            change (InvertibleSheaf.tensorProductObjIso L K).inv.app V.unop
                (Scheme.Modules.tmulRight L.obj (K.obj.presheaf.map i s₂)
                  (L.obj.presheaf.map i s₁)) =
              (InvertibleSheaf.tensorProduct L K).obj.presheaf.map i
                ((InvertibleSheaf.tensorProductObjIso L K).inv.app U.unop
                  (Scheme.Modules.tmulRight L.obj s₂ s₁))
            rw [← Quiver.Hom.op_unop i, ← Scheme.Modules.map_tmulRight]
            exact (InvertibleSheaf.tensorProductObjIso L K).inv.mapPresheaf.naturality_apply
              i.unop.op (Scheme.Modules.tmulRight L.obj s₂ s₁) }
      refine Sheaf.NonabelianH1.map_mk_eq_mk τ fun U g pq ↦ ?_
      apply Subtype.ext
      let U' : X.Opens := U.unop; let s₁ : Γ(L.obj, U') := pq.1.1; let s₂ : Γ(K.obj, U') := pq.2.1
      let u₁ := zariskiGmToUnit U' (((abelianSheafToGrpSheaf _).map pr₁).hom.app U g)
      let u₂ := zariskiGmToUnit U' (((abelianSheafToGrpSheaf _).map pr₂).hom.app U g)
      have hval (ψ : G2 ⟶ G) :
          (zariskiGmToUnit U' (((abelianSheafToGrpSheaf _).map ψ).hom.app U g)).val =
          U'.topIso.hom (show Additive Γ(U'.toScheme, ⊤)ˣ from
            ψ.hom.app U ((abelianSheafToGrpSheafObjEquiv G2 U).symm g).toAdd).toMul.val := by
        have hg : ((abelianSheafToGrpSheaf _).map ψ).hom.app U g =
            abelianSheafToGrpSheafObjEquiv (zariskiGm X) (op U')
              (.ofAdd (ψ.hom.app U ((abelianSheafToGrpSheafObjEquiv G2 U).symm g).toAdd)) := by
          have h := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv ψ U
            ((abelianSheafToGrpSheafObjEquiv G2 U).symm g)
          rwa [MulEquiv.apply_symm_apply] at h
        rw [hg, zariskiGmToUnit_ofAdd]; rfl
      have hu12 : zariskiGmToUnit U' (((abelianSheafToGrpSheaf _).map addMap).hom.app U g) =
          u₁ * u₂ := Units.ext <| by
        let a₁ : Additive Γ(U'.toScheme, ⊤)ˣ :=
          pr₁.hom.app U ((abelianSheafToGrpSheafObjEquiv G2 U).symm g).toAdd
        let a₂ : Additive Γ(U'.toScheme, ⊤)ˣ :=
          pr₂.hom.app U ((abelianSheafToGrpSheafObjEquiv G2 U).symm g).toAdd
        let a₁₂ : Additive Γ(U'.toScheme, ⊤)ˣ :=
          addMap.hom.app U ((abelianSheafToGrpSheafObjEquiv G2 U).symm g).toAdd
        have ha : a₁₂ = a₁ + a₂ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (·.hom) hadd) U)
          ((abelianSheafToGrpSheafObjEquiv G2 U).symm g).toAdd
        rw [Units.val_mul, hval addMap, hval pr₁, hval pr₂]
        change U'.topIso.hom a₁₂.toMul.val = U'.topIso.hom a₁.toMul.val * U'.topIso.hom a₂.toMul.val
        rw [ha, toMul_add, Units.val_mul, map_mul]
      change (InvertibleSheaf.tensorProductObjIso L K).inv.app U'
          (Scheme.Modules.tmulRight L.obj (u₂.val • s₂) (u₁.val • s₁)) =
        (zariskiGmToUnit U' (((abelianSheafToGrpSheaf _).map addMap).hom.app U g)).val •
          (InvertibleSheaf.tensorProductObjIso L K).inv.app U'
            (Scheme.Modules.tmulRight L.obj s₂ s₁)
      rw [hu12, Scheme.Modules.tmulRight_smul, LinearMap.map_smul, Scheme.Modules.Hom.app_smul,
        Scheme.Modules.Hom.app_smul, smul_smul, mul_comm u₂.val u₁.val, Units.val_mul]
    rw [← h3, hadd, Sheaf.H.map_add_apply, h1, h2]

@[simp]
lemma lineBundleToZariskiGmH1_mk (X : Scheme.{u}) (L : InvertibleSheaf X) :
    lineBundleToZariskiGmH1 X (Additive.ofMul (LineBundleClass.mk L)) =
      Sheaf.NonabelianH1.equivSheafH (zariskiGm X)
        (Sheaf.NonabelianH1.mk (lineBundleZariskiTorsor L)) :=
  LineBundleClass.lift_mk L

private def unitToModuleOfGlobalSection {Z : Scheme.{u}} (M : Z.Modules) (t : Γ(M, ⊤)) :
    𝟙_ Z.Modules ⟶ M :=
  (SheafOfModules.fullyFaithfulForget Z.ringCatSheaf).preimage
    { app W := ModuleCat.ofHom
        { toFun := fun r : Γ(Z, W.unop) ↦ r • M.presheaf.map (homOfLE le_top).op t
          map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ _
          map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ _ }
      naturality {W₁ W₂} i := ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
        let r' : Γ(Z, W₁.unop) := r; let r₂ : Γ(Z, W₂.unop) := Z.presheaf.map i r'
        change r₂ • M.presheaf.map (homOfLE (le_top : W₂.unop ≤ ⊤)).op t =
          M.presheaf.map i (r' • M.presheaf.map (homOfLE (le_top : W₁.unop ≤ ⊤)).op t)
        rw [← Quiver.Hom.op_unop i, M.map_smul, ← M.presheaf.map_comp_apply]; rfl }

/-- Injectivity of $\mathrm{Pic}(X) \hookrightarrow H^1_{\mathrm{Zar}}(X, \mathbb{G}_m)$. -/
theorem injective_lineBundleToZariskiGmH1 (X : Scheme.{u}) :
    Function.Injective (lineBundleToZariskiGmH1 X) := by
  rw [injective_iff_map_eq_zero]; intro a ha
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a.toMul
  have ha' : a = Additive.ofMul (LineBundleClass.mk L) :=
    Additive.toMul.injective (by simpa using hL.symm)
  subst ha'; rw [lineBundleToZariskiGmH1_mk,
    Sheaf.NonabelianH1.equivSheafH_eq_zero_iff, Sheaf.NonabelianH1.mk_eq_one_iff] at ha
  obtain ⟨s, -⟩ := ha
  have : IsIso (unitToModuleOfGlobalSection L.obj (s (op ⊤)).1) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦
      (ConcreteCategory.isIso_iff_bijective _).mpr <| by
        change Function.Bijective (fun r : Γ(X, W) ↦
          r • L.obj.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s (op ⊤)).1)
        simpa [Category.comp_id] using (Scheme.Modules.le_nonvanishingLocus_iff
          (s (op ⊤)).1 (𝟙 ⊤)).mp (s (op ⊤)).2.symm.le W (homOfLE le_top)
  exact Additive.toMul.injective (by
    simpa [LineBundleClass.mk_eq_one_iff] using
      ⟨(asIso (unitToModuleOfGlobalSection L.obj (s (op ⊤)).1)).symm⟩)

/-- The canonical injective homomorphism $\mathrm{Pic}(X) \hookrightarrow H^1_{\mathrm{ét}}(X,
\mathbb{G}_m)$. -/
@[expose] def lineBundleToEtaleGmH1 (X : Scheme.{u}) :
    Additive (LineBundleClass X) →+ X.smallEtaleGm.H 1 :=
  (zariskiToEtaleGmH1 X).comp (lineBundleToZariskiGmH1 X)

/-- Injectivity of $\mathrm{Pic}(X) \hookrightarrow H^1_{\mathrm{ét}}(X, \mathbb{G}_m)$. -/
theorem injective_lineBundleToEtaleGmH1 (X : Scheme.{u}) :
    Function.Injective (lineBundleToEtaleGmH1 X) :=
  (injective_zariskiToEtaleGmH1 X).comp (injective_lineBundleToZariskiGmH1 X)

/-- **First Chern class** $c_1 : \mathrm{Pic}(X) \to H^2_{\mathrm{ét}}(X, \mu_n)$ induced by the
Kummer exact sequence whenever $n \in \Gamma(X, \mathcal{O}_X)^\times$. -/
@[expose] def etaleFirstChernClass (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    Additive (LineBundleClass X) →+ (X.smallEtaleMu n).H 2 :=
  (smallEtaleKummerDeltaOne X n hn).comp (lineBundleToEtaleGmH1 X)

/-- Modulus reduction compatibility for the étale first Chern class $c_1$. -/
theorem etaleFirstChernClass_modReduction (X : Scheme.{u}) {m m' : ℕ} (h : m ∣ m')
    (hn : IsUnit (m : Γ(X, ⊤))) (hn' : IsUnit (m' : Γ(X, ⊤)))
    (a : Additive (LineBundleClass X)) :
    Sheaf.H.map (smallEtaleMuModReduction X h) 2 (etaleFirstChernClass X m' hn' a) =
      etaleFirstChernClass X m hn a :=
  smallEtaleKummerDeltaOne_modReduction X h hn hn' _

end ZariskiLineBundleTorsor

end PaperLib
