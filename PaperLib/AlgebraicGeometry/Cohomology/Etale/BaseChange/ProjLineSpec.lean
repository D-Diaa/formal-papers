/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.RingTheory.Henselian
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.LineBaseChange
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH
public import TauCeti.RingTheory.Idempotents.Jacobson
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveAffine
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
import TauCeti.Algebra.Category.Grp.Projective
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.Topology.Sheaves.Cohomology.Instances
/-! # Strictly Henselian Local Bases, `H¹` Base Change, and Exact Kummer Criteria for `ℙ¹_A`
Local site/acyclicity of `Spec A`, `G`-torsors, idempotents, `H¹_ét(ℙ¹_A, 𝔾_m) ≃+ ℤ`, line
bundles, `H¹(ℙ¹_A, μ_n^{⊗ r})` vanishing/base change, exact Kummer `q ≥ 2` criteria, separably
closed fibers & naturality (`04GG`, `095T`, `09XI`, `0A3S`, `0A48`; standard Lean axioms). -/
public section
noncomputable section
open CategoryTheory Abelian Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti
  TauCeti.AlgebraicGeometry TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped TensorProduct
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange
attribute [local instance high] instHasSheafifySmallEtaleAddCommGrpCat
  instHasExtSheafSmallEtaleAddCommGrpCat instHasSheafifyOpensAddCommGrpCat
  instHasExtSheafOpensAddCommGrpCat
/-- Named local `AddCommGroup` instance on small-étale sheaf cohomology `F.H q`. -/
@[reducible] local instance (priority := high) instAddCommGroupSheafHBC {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) : AddCommGroup (F.H q) :=
  @Abelian.Ext.instAddCommGroup _ _ CategoryTheory.sheafIsAbelian _ _ _ _

private lemma sheafH_iso_bijectiveBC {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ G) [IsIso f] (q : ℕ) :
    Function.Bijective (Sheaf.H.map f q) := Function.bijective_iff_has_inverse.mpr
  ⟨Sheaf.H.map (inv f) q, fun x ↦ (Sheaf.H.map_comp_apply f (inv f) x).symm.trans
    (IsIso.hom_inv_id f ▸ Sheaf.H.map_id_apply x), fun y ↦ (Sheaf.H.map_comp_apply (inv f) f
      y).symm.trans (IsIso.inv_hom_id f ▸ Sheaf.H.map_id_apply y)⟩

private def pbMuSpecBC {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ) :
    (smallEtaleMuTensor Y n r).H q →+ (smallEtaleMuTensor X n r).H q :=
  smallEtaleMuTensorCohomologyPullback f n r q

private def pbMuEquivSpecBC {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ)
    (hb : Function.Bijective (pbMuSpecBC f n r q)) : (smallEtaleMuTensor Y n r).H q ≃+
    (smallEtaleMuTensor X n r).H q := AddEquiv.ofBijective (pbMuSpecBC f n r q) hb

private lemma pbMuEquivSpecBC_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ)
    (hb : Function.Bijective (pbMuSpecBC f n r q)) (x : (smallEtaleMuTensor Y n r).H q) :
    pbMuEquivSpecBC f n r q hb x = pbMuSpecBC f n r q x := rfl

private lemma pb_bij_subSpecBC {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ)
    (hY : Subsingleton ((smallEtaleMuTensor Y n r).H q))
    (hX : Subsingleton ((smallEtaleMuTensor X n r).H q)) : Function.Bijective (pbMuSpecBC f n r q)
    := ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

private def chernTwistSpecBC (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : Γ(projectiveLine R, ⊤))) (s : ℕ) : muTensorGroup R n s →+
    (smallEtaleMuTensor (projectiveLine R) n (s + 1)).H 2 := chernTwistMap R n hn s

private def muH0SpecBC {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    (n r : ℕ) : muTensorGroup R n r →+ (smallEtaleMuTensor X n r).H 0 := muTensorToH0 π n r

private lemma muH0_bijW (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (muH0SpecBC (projectiveLine A ↘ Spec (.of A)) n r) :=
  muTensorToH0_projectiveLine_bijective A hn r

private lemma muH0_pbW {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {X Y : Scheme.{u}}
    (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) (n r : ℕ) (a : muTensorGroup R n r) :
    pbMuSpecBC f n r 0 (muH0SpecBC πY n r a) = muH0SpecBC πX n r (muTensorGroupMap φ n r a) :=
  muTensorToH0_pullback φ f πX πY hsq n r a

private lemma chernTwist_pbW {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (hnR : IsUnit (n : Γ(projectiveLine R, ⊤))) (hnS : IsUnit (n : Γ(projectiveLine S, ⊤)))
    (s : ℕ) (a : muTensorGroup R n s) :
    pbMuSpecBC (projectiveLineMap φ) n (s + 1) 2 (chernTwistSpecBC R n hnR s a) =
      chernTwistSpecBC S n hnS s (muTensorGroupMap φ n s a) :=
  chernTwistMap_pullback φ n hnR hnS s a

private lemma isUnit_nat_mapBC {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hn : IsUnit (n : R)) : IsUnit (n : S) := by simpa only [map_natCast] using hn.map φ

private lemma bijective_of_comp_eqBC {X Y Z : Type*} {f : X → Y} {g : Y → Z} {h : X → Z}
    (heq : g ∘ f = h) (hf : Function.Bijective f) (hh : Function.Bijective h) :
    Function.Bijective g :=
  ⟨fun b₁ b₂ hb ↦ let ⟨_, h₁⟩ := hf.2 b₁; let ⟨_, h₂⟩ := hf.2 b₂; h₁ ▸ h₂ ▸ congrArg f (hh.1
    (by rw [← heq, Function.comp_apply, Function.comp_apply, h₁, h₂, hb])),
   fun c ↦ let ⟨a, ha⟩ := hh.2 c; ⟨f a, (congrFun heq a).trans ha⟩⟩

private lemma bijective_left_of_comp_eqBC {X Y Z : Type*} {f : X → Y} {g : Y → Z} {h : X → Z}
    (heq : g ∘ f = h) (hg : Function.Bijective g) (hh : Function.Bijective h) :
    Function.Bijective f :=
  ⟨fun _ _ ha ↦ hh.1 (by rw [← heq, Function.comp_apply, Function.comp_apply, ha]),
   fun b ↦ let ⟨a, ha⟩ := hh.2 (g b); ⟨a, hg.1 ((congrFun heq a).trans ha)⟩⟩

private lemma bijective_left_iff_of_squareBC {X Y Z W : Type*} {f : X → Y} {g : Y → Z} {h : X → W}
    {k : W → Z} (hsq : ∀ x, g (f x) = k (h x)) (hh : Function.Bijective h)
    (hk : Function.Bijective k) : Function.Bijective g ↔ Function.Bijective f :=
  ⟨fun hg ↦ bijective_left_of_comp_eqBC (funext hsq) hg (hk.comp hh),
   fun hf ↦ bijective_of_comp_eqBC (funext hsq) hf (hk.comp hh)⟩

private lemma bijective_iff_of_iso_squareBC {X Y Z W : Type*} {f : X → Y} {g : Z → W} {e₁ : X → Z}
    {e₂ : Y → W} (hsq : ∀ x, g (e₁ x) = e₂ (f x)) (he₁ : Function.Bijective e₁)
    (he₂ : Function.Bijective e₂) : Function.Bijective f ↔ Function.Bijective g :=
  ⟨fun hf ↦ bijective_of_comp_eqBC (funext hsq) he₁ (he₂.comp hf),
   fun hg ↦ bijective_left_of_comp_eqBC (funext fun x ↦ (hsq x).symm) he₂ (hg.comp he₁)⟩

private lemma bijective_zmult_of_threeBC {G₁ G₂ G₃ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] (e₁ : ℤ ≃+ G₁) (f₂ : G₁ →+ G₂) (f₃ : G₂ →+ G₃) (hf₂ : Function.Bijective f₂)
    (hf₃ : Function.Bijective f₃) {c : G₃} (hc : f₃ (f₂ (e₁ 1)) = c) :
    Function.Bijective (zmultiplesHom G₃ c) := by
  let f : ℤ →+ G₃ := f₃.comp (f₂.comp e₁.toAddMonoidHom)
  rw [show (zmultiplesHom G₃ c : ℤ → G₃) = f from funext fun m ↦
    ((congrArg f (zsmul_one m).symm).trans ((map_zsmul f m 1).trans (congrArg (m • ·) hc))).symm]
  exact hf₃.comp (hf₂.comp e₁.bijective)

private lemma bijective_zmult_etaleH1GmBC (X : Scheme.{u}) (e₁ : ℤ ≃+ X.additiveUnitSheaf.H 1)
    (h90 : Function.Surjective (zariskiToEtaleLerayEdge X X.smallEtaleGm 1))
    {c₁ : X.additiveUnitSheaf.H 1} (h1 : e₁ 1 = c₁) :
    Function.Bijective (zmultiplesHom (X.smallEtaleGm.H 1)
      (zariskiToEtaleLerayEdge X X.smallEtaleGm 1
        (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv 1 c₁))) :=
  bijective_zmult_of_threeBC e₁ (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv 1)
    (zariskiToEtaleLerayEdge X X.smallEtaleGm 1)
    (((Sheaf.functorH (Opens.grothendieckTopology X) 1).mapIso
      (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).symm).addCommGroupIsoToAddEquiv.bijective)
    ⟨zariskiToEtaleLerayEdge_one_injective _ _, h90⟩
    (congrArg (fun z ↦ zariskiToEtaleLerayEdge X X.smallEtaleGm 1
      (Sheaf.H.map (smallEtaleGmPushforwardIsoAdditiveUnitSheaf X).inv 1 z)) h1)

private lemma injective_nsmul_of_torsionFreeBC {G : Type u} [AddCommGroup G] {n : ℕ}
    (h : ∀ x : G, n • x = 0 → x = 0) : Function.Injective (fun x : G ↦ n • x) :=
  fun x y hxy ↦ sub_eq_zero.mp (h (x - y) (by dsimp only at hxy; rw [smul_sub, hxy, sub_self]))

private lemma square_comm_of_surjBC {A B C D E F G H : Type*} {pA : E → A} {pB : F → B}
    {pC : G → C} {pD : H → D} {fAB : A → B} {fAC : A → C} {fBD : B → D} {fCD : C → D}
    {gEF : E → F} {gEG : E → G} {gFH : F → H} {gGH : G → H} (hpA : Function.Surjective pA)
    (h1 : ∀ e, fAB (pA e) = pB (gEF e)) (h2 : ∀ f, fBD (pB f) = pD (gFH f))
    (h3 : ∀ e, fAC (pA e) = pC (gEG e)) (h4 : ∀ g, fCD (pC g) = pD (gGH g))
    (hbot : ∀ e, gFH (gEF e) = gGH (gEG e)) (x : A) : fBD (fAB x) = fCD (fAC x) := by
  obtain ⟨e, rfl⟩ := hpA x; rw [h1, h2, h3, h4, hbot]

private lemma square_comm_of_inj_conjBC {A B C D A' B' C' D' : Type*} {fAB : A → B} {fAC : A → C}
    {fBD : B → D} {fCD : C → D} {fAB' : A' → B'} {fAC' : A' → C'} {fBD' : B' → D'} {fCD' : C' → D'}
    {iA : A → A'} {iB : B → B'} {iC : C → C'} {iD : D → D'} (hiD : Function.Injective iD)
    (h1 : ∀ y, fBD' (iB y) = iD (fBD y)) (h2 : ∀ x, fAB' (iA x) = iB (fAB x))
    (h3 : ∀ z, fCD' (iC z) = iD (fCD z)) (h4 : ∀ x, fAC' (iA x) = iC (fAC x))
    (hsq' : ∀ x', fBD' (fAB' x') = fCD' (fAC' x')) (x : A) : fBD (fAB x) = fCD (fAC x) :=
  hiD ((h1 _).symm.trans <| (congrArg fBD' (h2 x).symm).trans <|
    (hsq' (iA x)).trans <| (congrArg fCD' (h4 x)).trans (h3 _))

private lemma muTensorGroupMap_squareBC {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] [CommRing R₄] {f₁ : R₁ →+* R₂} {f₂ : R₂ →+* R₄} {g₁ : R₁ →+* R₃}
    {g₂ : R₃ →+* R₄} (h : f₂.comp f₁ = g₂.comp g₁) (n r : ℕ) (a : muTensorGroup R₁ n r) :
    muTensorGroupMap f₂ n r (muTensorGroupMap f₁ n r a) =
      muTensorGroupMap g₂ n r (muTensorGroupMap g₁ n r a) := by
  rw [← AddMonoidHom.comp_apply, ← muTensorGroupMap_comp, h, muTensorGroupMap_comp]; rfl

private lemma subsingleton_iff_exact_nsmulBC {A0 A1 B1 : Type u} [AddCommGroup A0]
    [AddCommGroup A1] [AddCommGroup B1] {n : ℕ} (δ : A0 →+ B1) (ι : B1 →+ A1)
    (hEx1 : ∀ x : A0, δ x = 0 ↔ ∃ y : A0, n • y = x)
    (hEx2 : ∀ z : B1, ι z = 0 ↔ ∃ x : A0, δ x = z)
    (hEx3 : ∀ w : A1, n • w = 0 ↔ ∃ z : B1, ι z = w) :
    Subsingleton B1 ↔ Function.Surjective (fun x : A0 ↦ n • x) ∧
      Function.Injective (fun x : A1 ↦ n • x) :=
  ⟨fun _ ↦ ⟨fun y ↦ (hEx1 y).mp (Subsingleton.elim _ _), fun x₁ x₂ hx ↦ by
      obtain ⟨u, hu⟩ := (hEx3 (x₁ - x₂)).mp (by dsimp only at hx; rw [smul_sub, hx, sub_self])
      rw [Subsingleton.elim u 0, map_zero] at hu; exact sub_eq_zero.mp hu.symm⟩,
   fun ⟨hSurj, hInj⟩ ↦ subsingleton_of_forall_eq 0 fun y ↦ by
      obtain ⟨z, hz⟩ := (hEx2 y).mp (hInj (((hEx3 (ι y)).mpr ⟨y, rfl⟩).trans (smul_zero n).symm))
      obtain ⟨w, hw⟩ := hSurj z; exact hz.symm.trans ((hEx1 z).mpr ⟨w, hw⟩)⟩

private lemma chernTwist_bijective_iff_torsionFreeBC {A1 A2 B2 C0 C2 : Type u}
    [AddCommGroup A1] [AddCommGroup A2] [AddCommGroup B2] [AddCommGroup C0] {n : ℕ} [NeZero n]
    (e1 : ℤ ≃+ A1) (δ : A1 →+ B2) (ι : B2 →+ A2) (hEx1 : ∀ x : A1, δ x = 0 ↔ ∃ y : A1, n • y = x)
    (hEx2 : ∀ z : B2, ι z = 0 ↔ ∃ x : A1, δ x = z)
    (hEx3 : ∀ w : A2, n • w = 0 ↔ ∃ z : B2, ι z = w)
    (eDom : ZMod n ≃+ C0) (eCod : B2 → C2) (heCod : Function.Bijective eCod)
    (c : C0 → C2) (hcInj : Function.Injective c) :
    Function.Bijective c ↔ ∀ x : A2, n • x = 0 → x = 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n; let eCodEquiv : B2 ≃ C2 := Equiv.ofBijective eCod heCod
  let qδ : ZMod n → B2 := fun a ↦ δ (e1 (a.val : ℤ))
  have hqδInj : Function.Injective qδ := fun a b hab ↦ by
    obtain ⟨y, hy⟩ := (hEx1 (e1 ((a.val : ℤ) - (b.val : ℤ)))).mp
      (by rw [map_sub, map_sub, sub_eq_zero]; exact hab)
    obtain ⟨k, rfl⟩ := e1.surjective y; rw [← map_nsmul] at hy
    have hInt : (a.val : ℤ) - (b.val : ℤ) = (n : ℤ) * k := nsmul_eq_mul n k ▸ e1.injective hy.symm
    have hz : ((a.val : ℤ) : ZMod n) = ((b.val : ℤ) : ZMod n) := sub_eq_zero.mp <| by
      rw [← Int.cast_sub, hInt, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz
  refine ⟨fun hBij x hx ↦ ?_, fun hTors ↦ ?_⟩
  · obtain ⟨z, hz⟩ := (hEx3 x).mp hx
    let eH2 := eCodEquiv.trans ((Equiv.ofBijective _ hBij).symm.trans eDom.symm.toEquiv)
    obtain ⟨a, ha⟩ := (Finite.injective_iff_bijective.mp (eH2.injective.comp hqδInj)).2 (eH2 z)
    rw [← hz, ← eH2.injective ha]; exact (hEx2 _).mpr ⟨_, rfl⟩
  · have hqδSurj : Function.Surjective qδ := fun z ↦ by
      obtain ⟨p, hp⟩ := (hEx2 z).mp (hTors _ ((hEx3 _).mpr ⟨z, rfl⟩))
      obtain ⟨m, rfl⟩ := e1.surjective p
      have hnPos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hlt : (m % (n : ℤ)).toNat < n := by
        have := Int.emod_lt_of_pos m hnPos; have := Int.emod_nonneg m (ne_of_gt hnPos); omega
      let a : ZMod n := ((m % (n : ℤ)).toNat : ZMod n)
      have haVal : (a.val : ℤ) = m % (n : ℤ) := by
        rw [ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg (Int.emod_nonneg m (ne_of_gt hnPos))]
      have hdiv : δ (e1 ((n : ℤ) * (m / (n : ℤ)))) = 0 :=
        (hEx1 _).mpr ⟨e1 (m / (n : ℤ)), by rw [← map_nsmul, nsmul_eq_mul]⟩
      refine ⟨a, ?_⟩; rw [← hp]; change δ (e1 (a.val : ℤ)) = δ (e1 m)
      rw [show m = (a.val : ℤ) + (n : ℤ) * (m / (n : ℤ)) by rw [haVal, Int.emod_add_mul_ediv],
        map_add, map_add, hdiv, add_zero]
    let eQ : ZMod n ≃ B2 := Equiv.ofBijective qδ ⟨hqδInj, hqδSurj⟩
    have hψBij := Finite.injective_iff_bijective.mp <| eQ.symm.injective.comp <|
      eCodEquiv.symm.injective.comp (hcInj.comp eDom.injective)
    exact ⟨hcInj, fun y ↦ let ⟨a, ha⟩ := hψBij.2 (eQ.symm (eCodEquiv.symm y))
      ⟨eDom a, eCodEquiv.symm.injective (eQ.symm.injective ha)⟩⟩

private def gmH1EquivZMultBC (X : Scheme.{u}) (g : X.smallEtaleGm.H 1)
    (hbij : Function.Bijective (zmultiplesHom (X.smallEtaleGm.H 1) g)) :
    ℤ ≃+ X.smallEtaleGm.H 1 := AddEquiv.ofBijective _ hbij

private lemma gmH1EquivZMultBC_one (X : Scheme.{u}) (g : X.smallEtaleGm.H 1)
    (hbij : Function.Bijective (zmultiplesHom (X.smallEtaleGm.H 1) g)) :
    gmH1EquivZMultBC X g hbij 1 = g := one_zsmul g

private lemma map_addEquiv_int_eqBC {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (e1 : ℤ ≃+ G) (e2 : ℤ ≃+ H) (h : f (e1 1) = e2 1) (m : ℤ) : f (e1 m) = e2 m := by
  rw [← (smul_eq_mul m 1).trans (mul_one m), map_zsmul, map_zsmul, map_zsmul, h]

private lemma nat_cases_fourBC {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : ∀ d, P (d + 3)) : ∀ q, P q | 0 => h0 | 1 => h1 | 2 => h2 | d + 3 => h3 d

private lemma smallEtalePowHom_eq_nsmulBC (S : Scheme.{u}) (n : ℕ) :
    S.smallEtalePowHom n = n • 𝟙 S.smallEtaleGm := by
  induction n with
  | zero => rw [zero_smul]; exact Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun u ↦ (S.smallEtalePowHom_app_apply 0 U.unop
        u).trans (by rw [pow_zero, ofMul_one]; rfl)
  | succ m ih =>
    rw [succ_nsmul, ← ih]; refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun u ↦ ?_
    let u' : Additive Γ(U.unop.left, ⊤)ˣ := u
    change (S.smallEtalePowHom (m + 1)).hom.app (op U.unop) u' =
      (S.smallEtalePowHom m).hom.app (op U.unop) u' + u
    rw [S.smallEtalePowHom_app_apply (m + 1) U.unop u', S.smallEtalePowHom_app_apply m U.unop u']
    exact show Additive.ofMul (u'.toMul ^ (m + 1)) = Additive.ofMul (u'.toMul ^ m) + u' by
      rw [pow_succ, ofMul_mul, ofMul_toMul]

private lemma ext_postcomp_nsmul_idBC {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {I G : A} {φ : G ⟶ G} {n : ℕ} (hφ : φ = n • 𝟙 G) (i : ℕ) (x : Ext I G i) :
    (Ext.mk₀ φ).postcomp I (add_zero i) x = n • x := by
  subst hφ; induction n with
  | zero => rw [zero_smul, zero_smul, Ext.mk₀_zero]; exact Ext.comp_zero x G 0 i (add_zero i)
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, Ext.mk₀_add]
    change x.comp (Ext.mk₀ (m • 𝟙 G) + Ext.mk₀ (𝟙 G)) (add_zero i) = _
    rw [Ext.comp_add, Ext.comp_mk₀_id]; exact congrArg (· + x) ih

private lemma map_smallEtalePowHom_applyBC (X : Scheme.{u}) (n q : ℕ) (x : X.smallEtaleGm.H q) :
    Sheaf.H.map (X.smallEtalePowHom n) q x = n • x :=
  @ext_postcomp_nsmul_idBC _ _ CategoryTheory.sheafIsAbelian _ _ _ _ _
    (smallEtalePowHom_eq_nsmulBC X n) q x

private lemma exists_kummer_exact_seqBC (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (q : ℕ) :
    ∃ (δ : X.smallEtaleGm.H q →+ (X.smallEtaleMu n).H (q + 1))
      (ι : (X.smallEtaleMu n).H (q + 1) →+ X.smallEtaleGm.H (q + 1)),
      (∀ x : X.smallEtaleGm.H q, δ x = 0 ↔ ∃ y : X.smallEtaleGm.H q, n • y = x) ∧
      (∀ z : (X.smallEtaleMu n).H (q + 1), ι z = 0 ↔ ∃ x : X.smallEtaleGm.H q, δ x = z) ∧
      (∀ w : X.smallEtaleGm.H (q + 1), n • w = 0 ↔ ∃ z, ι z = w) := by
  have hSE := Scheme.shortExact_smallEtaleKummerShortComplex X n hn
  refine ⟨Sheaf.H.δ hSE q (q + 1) rfl, Sheaf.H.map (X.smallEtaleMuToGm n) (q + 1),
    fun x ↦ (Sheaf.H.exact_map_δ hSE q (q + 1) rfl x).trans
      ⟨fun ⟨y, hy⟩ ↦ ⟨y, (map_smallEtalePowHom_applyBC X n q y).symm.trans hy⟩,
       fun ⟨y, hy⟩ ↦ ⟨y, (map_smallEtalePowHom_applyBC X n q y).trans hy⟩⟩,
    Sheaf.H.exact_δ_map hSE q (q + 1) rfl,
    fun w ↦ ⟨fun hw ↦ (Sheaf.H.exact_map_map hSE (q + 1) w).mp
        ((map_smallEtalePowHom_applyBC X n (q + 1) w).trans hw),
      fun h ↦ (map_smallEtalePowHom_applyBC X n (q + 1) w).symm.trans
        ((Sheaf.H.exact_map_map hSE (q + 1) w).mpr h)⟩⟩

private def zmodTensorZModEquivBC (n : ℕ) : TensorProduct ℤ (ZMod n) (ZMod n) ≃+ ZMod n :=
  AddEquiv.ofBijective (TensorProduct.lift (LinearMap.mul ℤ (ZMod n))).toAddMonoidHom <|
    Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ x ⊗ₜ[ℤ] (1 : ZMod n), fun t ↦
      TensorProduct.inductionOn t (fun a b ↦ by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective b
        change (a * (k : ZMod n)) ⊗ₜ[ℤ] (1 : ZMod n) = a ⊗ₜ[ℤ] (k : ZMod n)
        rw [mul_comm a _, ← zsmul_eq_mul, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one])
        (fun _ _ h₁ h₂ ↦ by dsimp only at h₁ h₂ ⊢; rw [map_add, TensorProduct.add_tmul, h₁, h₂]),
      mul_one⟩

private def muTensorGroupEquivZModBC (A : Type u) [CommRing A] [Nontrivial A] {n : ℕ}
    (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    ∀ r : ℕ, ZMod n ≃+ muTensorGroup A n r
  | 0 => ⟨⟨ULift.up, ULift.down, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  | s + 1 =>
    have : NeZero n := ⟨by rintro rfl; simp at hn⟩
    have : IsCyclic (rootsOfUnity n A) :=
      ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
    let e1 := (isPrimitiveRoot_of_sep hn ζ hsep).zmodEquivRootsOfUnity
    let rec go : ∀ t : ℕ, ZMod n ≃+ muTensorGroup A n (t + 1)
      | 0 => e1 | t + 1 => (zmodTensorZModEquivBC n).symm.trans
          (TensorProduct.congr (go t).toIntLinearEquiv e1.toIntLinearEquiv).toAddEquiv
    go s

private lemma exists_smallEtaleMuTensor_iso_muBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Nonempty ((projectiveLine A).smallEtaleMu n ≅ smallEtaleMuTensor (projectiveLine A) n r) := by
  obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
  let π := projectiveLine A ↘ Spec (.of A)
  have := isIso_smallEtaleMuTensorConstHom π hn 1; have := isIso_smallEtaleMuTensorConstHom π hn r
  let eG := ((muTensorGroupEquivZModBC A hn ζ hsep hpow 1).symm.trans
    (muTensorGroupEquivZModBC A hn ζ hsep hpow r)).toAddCommGrpIso
  exact ⟨(smallEtaleMuTensorOneIso (projectiveLine A) n).symm ≪≫
    (asIso (smallEtaleMuTensorConstHom π n 1)).symm ≪≫
    (constantSheaf (projectiveLine A).smallEtaleTopology AddCommGrpCat.{u}).mapIso eG ≪≫
    asIso (smallEtaleMuTensorConstHom π n r)⟩

private lemma isSepClosed_residueField_fieldBC (k : Type u) [Field k] [IsSepClosed k] :
    IsSepClosed (IsLocalRing.ResidueField k) :=
  let e : k ≃+* IsLocalRing.ResidueField k := RingEquiv.ofBijective (IsLocalRing.residue k)
    ⟨(IsLocalRing.residue k).injective, IsLocalRing.residue_surjective⟩
  ⟨fun p hp ↦ by
    have hsp : ((p.map e.symm.toRingHom).map e.toRingHom).Splits :=
      IsSepClosed.splits_domain (p.map e.symm.toRingHom) hp.map
    rwa [Polynomial.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm, Polynomial.map_id] at hsp⟩

private lemma baseRing_comp_overBC {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) {U V : X.Etaleᵒᵖ} (φ : U ⟶ V) :
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (V.unop.hom ≫ π).appTop).hom =
      φ.unop.left.appTop.hom.comp ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom :=
  congrArg CommRingCat.Hom.hom (by
    rw [← MorphismProperty.Over.w φ.unop, Category.assoc, Scheme.Hom.comp_appTop, ← Category.assoc]
    rfl)

private lemma baseRing_pushHom_commBC {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) (U : Y.Etaleᵒᵖ) :
    ((smallEtaleStructPushHom f).hom.app U).hom.comp
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ πY).appTop).hom =
      ((Scheme.ΓSpecIso (.of S)).inv ≫
        ((f.smallEtaleBaseChange.obj U.unop).hom ≫ πX).appTop).hom.comp φ := by
  have hinv : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact Scheme.ΓSpecIso_naturality _
  have hscheme : ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
      pullback.fst U.unop.hom f) ≫ (U.unop.hom ≫ πY) =
      ((f.smallEtaleBaseChange.obj U.unop).hom ≫ πX) ≫ Spec.map (CommRingCat.ofHom φ) :=
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.condition_assoc πY)).trans <|
      ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ f ≫ πY)
        (CategoryTheory.Over.w (f.smallEtaleBaseChangeCompForgetIso.hom.app U.unop)))).trans <|
      (congrArg (_ ≫ ·) hsq).trans (Category.assoc _ _ _).symm
  exact congrArg CommRingCat.Hom.hom <| (Category.assoc _ _ _).trans <|
    (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·) ((Scheme.Hom.comp_appTop _ _).symm.trans <|
      (congrArg Scheme.Hom.appTop hscheme).trans (Scheme.Hom.comp_appTop _ _))).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hinv).trans (Category.assoc _ _ _)

private def muTensorZeroToOnePresheafBC {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) {n : ℕ} (ζ : rootsOfUnity n R) :
    muTensorPresheaf X n 0 ⟶ muTensorPresheaf X n 1 where
  app U := AddCommGrpCat.ofHom ((muTensorPair Γ(U.unop.left, ⊤) n 0).flip
    ((restrictRootsOfUnity ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom
      n).toAdditive (Additive.ofMul ζ)))
  naturality {_ _} ψ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun c ↦ by
    let c₀ : ULift.{u} (ZMod n) := c
    change c₀.down • _ = (restrictRootsOfUnity ψ.unop.left.appTop.hom n).toAdditive (c₀.down • _)
    rw [ZMod.map_smul]; congr 1; apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    exact congrArg (fun g ↦ g ((ζ : Rˣ) : R)) (baseRing_comp_overBC π ψ)

private def muTensorZeroToOneBC {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) {n : ℕ} (ζ : rootsOfUnity n R) :
    smallEtaleMuTensor X n 0 ⟶ smallEtaleMuTensor X n 1 :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (muTensorZeroToOnePresheafBC π ζ)

private lemma muTensorZeroToOne_pullbackBC {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) {n : ℕ} (ζ : rootsOfUnity n R) (q : ℕ)
    (x : (smallEtaleMuTensor Y n 0).H q) :
    pbMuSpecBC f n 1 q (Sheaf.H.map (muTensorZeroToOneBC πY ζ) q x) =
      Sheaf.H.map (muTensorZeroToOneBC πX (restrictRootsOfUnity φ n ζ)) q
        (pbMuSpecBC f n 0 q x) := by
  refine smallEtaleSheafCohomologyPullback_naturality f _ _ ?_ q x
  let J := X.smallEtaleTopology
  let adj := sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}
  apply (adj.homEquiv _ _).injective
  refine (adj.homEquiv_naturality_left (muTensorZeroToOnePresheafBC πY ζ) _).trans
    (Eq.trans ?_ (adj.homEquiv_naturality_right (smallEtaleMuTensorPushHom f n 0) _).symm)
  dsimp only [adj, muTensorZeroToOneBC]
  rw [homEquiv_smallEtaleMuTensorPushHom, homEquiv_smallEtaleMuTensorPushHom]
  apply NatTrans.ext; funext U; let V := f.smallEtaleBaseChange.op.obj U
  let gX := muTensorZeroToOnePresheafBC πX (restrictRootsOfUnity φ n ζ)
  have hnat := (NatTrans.congr_app (toSheafify_naturality J gX) V).symm
  change ((muTensorZeroToOnePresheafBC πY ζ).app U ≫ (muTensorPresheafPushHom f n 1).app U) ≫ _ =
    (muTensorPresheafPushHom f n 0).app U ≫ ((toSheafify J (muTensorPresheaf X n 0)).app V ≫
      ((presheafToSheaf J AddCommGrpCat.{u}).map gX).hom.app V)
  refine (congrArg (· ≫ (toSheafify J (muTensorPresheaf X n 1)).app V) ?_).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat.symm))
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro c; let c₀ : ULift.{u} (ZMod n) := c
  refine (ZMod.map_smul (restrictRootsOfUnity ((smallEtaleStructPushHom f).hom.app U).hom
    n).toAdditive c₀.down _).trans (congrArg (c₀.down • ·) <| Additive.toMul.injective <|
      Subtype.ext <| Units.ext <| congrArg (fun g ↦ g ((ζ : Rˣ) : R))
        (baseRing_pushHom_commBC φ f πX πY hsq U))

private lemma isIso_muTensorZeroToOneBC {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A)) {n : ℕ}
    (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    IsIso (muTensorZeroToOneBC π ζ) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have : IsCyclic (rootsOfUnity n A) := ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
  have hprim := isPrimitiveRoot_of_sep hn ζ hsep
  let e0 : muTensorGroup A n 0 ≃+ muTensorGroup A n 1 := AddEquiv.trans
    ⟨⟨ULift.down, ULift.up, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ hprim.zmodEquivRootsOfUnity
  have := isIso_smallEtaleMuTensorConstHom π hn 0; have := isIso_smallEtaleMuTensorConstHom π hn 1
  have hsq : smallEtaleMuTensorConstHom π n 0 ≫ muTensorZeroToOneBC π ζ =
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map e0.toAddCommGrpIso.hom ≫
        smallEtaleMuTensorConstHom π n 1 := by
    change (presheafToSheaf _ _).map _ ≫ (presheafToSheaf _ _).map _ =
      (presheafToSheaf _ _).map _ ≫ (presheafToSheaf _ _).map _
    rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    apply NatTrans.ext; funext U; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro c
    let ψ := ((Scheme.ΓSpecIso (.of A)).inv ≫ (U.unop.hom ≫ π).appTop).hom
    refine (ZMod.map_smul (restrictRootsOfUnity ψ n).toAdditive c.down
      (Additive.ofMul ζ)).symm.trans (congrArg (restrictRootsOfUnity ψ n).toAdditive ?_)
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective c.down
    change c.down • Additive.ofMul ζ = hprim.zmodEquivRootsOfUnity c.down
    rw [← hk, Int.cast_smul_eq_zsmul]; exact Additive.toMul.injective <| Subtype.ext <|
      (hprim.coe_zmodEquivRootsOfUnity_apply_intCast k).symm
  rw [(IsIso.eq_inv_comp _).mpr hsq]; infer_instance

private lemma isIso_muTensorZeroToOne_mapBC {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (φ : A →+* B) {X : Scheme.{u}} (π : X ⟶ Spec (.of B)) {n : ℕ} (hn : IsUnit (n : A))
    (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val)) :
    IsIso (muTensorZeroToOneBC π (restrictRootsOfUnity φ n ζ)) :=
  isIso_muTensorZeroToOneBC π (isUnit_nat_mapBC φ hn) (restrictRootsOfUnity φ n ζ)
    (fun i j hij ↦ by
      change IsUnit (φ ((ζ : Aˣ) : A) ^ i.val - φ ((ζ : Aˣ) : A) ^ j.val)
      rw [← map_pow, ← map_pow, ← map_sub]; exact (hsep i j hij).map φ)
    (rootsOfUnity_eq_pow_of_isLocalRing φ hn ζ hsep)
/-! ### Part 1: Strictly Henselian Local Base (`Spec A`) — Local Site, Acyclicity, Idempotents -/
section StrictlyHenselianBase
/-- **Strictly Henselian local site (Stacks `04GG`; SGA 4 VIII)**: `(Spec A)_ét` is a local site. -/
theorem isLocalSite_smallEtaleTopology_spec (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] : (Spec (.of A)).smallEtaleTopology.IsLocalSite := by
  let S := Spec (.of A); let k := IsLocalRing.ResidueField A
  let s : Spec (.of k) ⟶ S := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  have : HasTerminal S.Etale := inferInstance; refine ⟨fun R hR ↦ ?_⟩
  let e : ⊤_ S.Etale ≅ Scheme.Etale.mk (𝟙 S) := terminalIsoIsTerminal (Scheme.Etale.mkIdTerminal S)
  let R' := R.pullback e.inv; have hR' := S.smallEtaleTopology.pullback_stable e.inv hR
  obtain ⟨Y, g, hg, φ, -⟩ :=
    (Scheme.pointSmallEtale s).jointly_surjective R' hR' (Over.homMk s (Category.comp_id s))
  obtain ⟨y, hy, rfl⟩ := Over.homMk_surjective φ; dsimp only [Scheme.Etale.forget_obj_left,
    Scheme.Etale.forget_obj_hom, Over.mk_left, Over.mk_hom] at y hy
  obtain ⟨B, j, _, hjMem, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y.base default) (U := ⊤) (by simp)
  have hjRange : Set.range y.base ⊆ Set.range j.base := fun _ ⟨a, ha⟩ ↦
    ha ▸ Subsingleton.elim a default ▸ hjMem
  let yLift := IsOpenImmersion.lift j y hjRange; have hyLift := IsOpenImmersion.lift_fac j y hjRange
  have : Etale (j ≫ Y.hom) := Etale.etale_comp j Y.hom
  let fRing := Spec.preimage (j ≫ Y.hom); have hfRing := Spec.map_preimage (j ≫ Y.hom)
  let _ : Algebra A B := fRing.hom.toAlgebra; have hEtAlg : Algebra.Etale A B :=
    RingHom.etale_algebraMap.mp <| (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (hfRing ▸ inferInstance)
  let ψRing := Spec.preimage yLift; have hψRing := Spec.map_preimage yLift
  have hψComm : fRing ≫ ψRing = CommRingCat.ofHom (IsLocalRing.residue A) :=
    Spec.map_injective (by rw [Spec.map_comp, hψRing, hfRing, ← Category.assoc yLift, hyLift, hy])
  let ψ : B →ₐ[A] k :=
    { ψRing.hom with commutes' a := congrArg (fun m : _ ⟶ CommRingCat.of k ↦ m a) hψComm }
  obtain ⟨σ, -⟩ := (TauCeti.HenselianLocalRing.comp_bijective (R := A) (S := B)).2 ψ
  have hσComp : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (j ≫ Y.hom) = 𝟙 S := by
    rw [← hfRing, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun a ↦ σ.commutes a)
  let l : Scheme.Etale.mk (𝟙 S) ⟶ Y :=
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ j)
      (by change (_ ≫ j) ≫ Y.hom = 𝟙 S; rw [Category.assoc]; exact hσComp)
  have hReInv : R e.inv := by
    have hlg : l ≫ g = 𝟙 _ := (Scheme.Etale.mkIdTerminal S).hom_ext _ _
    simpa [R', Sieve.pullback_apply] using (hlg ▸ R'.downward_closed hg l : R' (𝟙 _))
  rw [← Sieve.id_mem_iff_eq_top, ← e.hom_inv_id]; exact R.downward_closed hReInv e.hom

/-- **Higher étale cohomology vanishes over strictly Henselian `Spec A` (SGA 4 VIII)**. -/
theorem subsingleton_spec_H_succ_of_strictlyHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton (F.H (q + 1)) := by
  let _ : (Spec (.of A)).smallEtaleTopology.IsLocalSite := isLocalSite_smallEtaleTopology_spec A
  have := GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{u}
    (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}
  have : Projective ((constantSheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) :=
    (constantSheafΓAdj _ AddCommGrpCat.{u}).map_projective _ inferInstance
  exact Abelian.Ext.subsingleton_of_projective _ F q

/-- **Every `G`-torsor over strictly Henselian `Spec A` is trivial** (`NonabelianH1 G = 0`). -/
theorem subsingleton_spec_nonabelianH1_of_strictlyHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (G : Sheaf (Spec (.of A)).smallEtaleTopology GrpCat.{u}) :
    Subsingleton (Sheaf.NonabelianH1 G) := by
  let _ : (Spec (.of A)).smallEtaleTopology.IsLocalSite := isLocalSite_smallEtaleTopology_spec A
  have htriv (P : Sheaf.Torsor G) : Sheaf.NonabelianH1.mk P = 1 := by
    rw [Sheaf.NonabelianH1.mk_eq_one_iff]
    have hcov := GrothendieckTopology.IsLocalSite.eq_top_of_mem _ (P.coversTop (⊤_ _))
    have h1 : (⊤ : Sieve (⊤_ (Spec (.of A)).Etale)).arrows (𝟙 _) := trivial
    rw [← hcov] at h1; obtain ⟨⟨V, ⟨pV⟩⟩, ⟨fV⟩⟩ := h1
    refine ⟨fun X ↦ P.sheaf.obj.map (terminal.from X.unop).op (P.sheaf.obj.map fV.op pV),
      fun {X Y} g ↦ ?_⟩
    rw [← types_comp_apply (P.sheaf.obj.map (terminal.from X.unop).op) (P.sheaf.obj.map g),
      ← P.sheaf.obj.map_comp, show (terminal.from X.unop).op ≫ g = (terminal.from Y.unop).op from
        Quiver.Hom.unop_inj (terminal.hom_ext _ _)]
  refine ⟨fun x y ↦ ?_⟩; induction x using Sheaf.NonabelianH1.ind with | h P =>
  induction y using Sheaf.NonabelianH1.ind with | h Q => rw [htriv P, htriv Q]

/-- **Unique lifting of complete orthogonal idempotents in integral algebras (Stacks `09XI`)**. -/
theorem existsUnique_orthogonalIdempotents_lift_of_isIntegral (A S : Type u) [CommRing A]
    [HenselianLocalRing A] [CommRing S] [Algebra A S] [Algebra.IsIntegral A S] {ι : Type*}
    [Fintype ι] (e : ι → S ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A S))
    (he : CompleteOrthogonalIdempotents e) :
    ∃! f : ι → S, CompleteOrthogonalIdempotents f ∧
      ∀ i, Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A S)) (f i) = e i := by
  classical
  have := Ideal.henselianRing_map_of_isIntegral (R := A) (S := S) (IsLocalRing.maximalIdeal A)
  exact he.existsUnique_lift_of_henselianRing
end StrictlyHenselianBase
/-! ### Part 2: `H¹_ét(ℙ¹_A, 𝔾_m) ≃+ ℤ`, Exact Kummer Criteria, and Specialization Naturality -/
section UnconditionalLowerDegreeAndKummer
private lemma zariskiToEtale_surj_projLineBC (A : Type u) [CommRing A] :
    Function.Surjective (zariskiToEtaleLerayEdge (projectiveLine A)
      (projectiveLine A).smallEtaleGm 1) :=
  (zariskiToEtaleLerayEdge_bijective_of_isZero_higherDirectImage (projectiveLine A) fun _ hq ↦
    Nat.lt_one_iff.mp hq ▸ isZero_higherDirectImage_one_smallEtaleGm (projectiveLine A)).2

/-- **Unique lifting of line bundles along `ℙ¹_k ↪ ℙ¹_A` (SGA 1 Exposé X §2.1; Stacks `0A48`)**. -/
theorem existsUnique_picard_lift_projectiveLineClosedFiber (A : Type u) [CommRing A]
    [IsLocalRing A] (y : LineBundleClass (projectiveLine (IsLocalRing.ResidueField A))) :
    ∃! x : LineBundleClass (projectiveLine A),
      LineBundleClass.pullbackHom (projectiveLineClosedFiber A) x = y := by
  obtain ⟨d, hd⟩ :=
    (projectiveLineLocalPicardEquiv (IsLocalRing.ResidueField A)).symm.surjective (Additive.ofMul y)
  have hy := Additive.ofMul.injective
    ((projectiveLineLocalPicardEquiv_symm_apply _ d).symm.trans hd)
  have hLift : LineBundleClass.pullbackHom (projectiveLineClosedFiber A)
      (projectiveLineTwistingClass A d) = y := by
    change LineBundleClass.pullbackHom (projectiveLineMap (IsLocalRing.residue A)) _ = y
    rw [LineBundleClass.pullbackHom_apply, projectiveLineTwistingClass_pullback_map, hy]
  exact ⟨projectiveLineTwistingClass A d, hLift, fun x hx ↦
    projectiveLineClosedFiber_pullback_picard_injective A (hx.trans hLift.symm)⟩

/-- **Functoriality of closed-fiber Picard specialization under local homomorphisms**. -/
theorem projectiveLineClosedFiberPicardEquiv_naturality {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ]
    (x : LineBundleClass (projectiveLine A)) :
    LineBundleClass.pullbackHom (projectiveLineClosedFiber B)
        (LineBundleClass.pullbackHom (projectiveLineMap φ) x) =
      LineBundleClass.pullbackHom (projectiveLineMap (IsLocalRing.ResidueField.map φ))
        (LineBundleClass.pullbackHom (projectiveLineClosedFiber A) x) := by
  obtain ⟨m, hm⟩ := (projectiveLineLocalPicardEquiv A).symm.surjective (Additive.ofMul x)
  have hx := Additive.ofMul.injective
    (hm.symm.trans (projectiveLineLocalPicardEquiv_symm_apply A m))
  subst hx; change LineBundleClass.pullbackHom (projectiveLineMap (IsLocalRing.residue B)) _ =
    LineBundleClass.pullbackHom _ (LineBundleClass.pullbackHom (projectiveLineMap _) _)
  simp only [LineBundleClass.pullbackHom_apply, projectiveLineTwistingClass_pullback_map]

private theorem projLineEtaleH1Gm_bijBC (A : Type u) [CommRing A] [IsLocalRing A] :
    Function.Bijective
      (zmultiplesHom ((projectiveLine A).smallEtaleGm.H 1) (twistingEtaleClass A)) :=
  bijective_zmult_etaleH1GmBC (projectiveLine A) (projectiveLineZariskiH1Equiv A)
    (zariskiToEtale_surj_projLineBC A) (projectiveLineZariskiH1Equiv_one A)

/-- **Unconditional `H¹_ét(ℙ¹_A, 𝔾_m) ≃+ ℤ`** over any local ring `A`, sending `1` to `𝒪(1)`. -/
def projLineEtaleH1GmEquivInt (A : Type u) [CommRing A] [IsLocalRing A] :
    ℤ ≃+ (projectiveLine A).smallEtaleGm.H 1 :=
  gmH1EquivZMultBC (projectiveLine A) (twistingEtaleClass A) (projLineEtaleH1Gm_bijBC A)

/-- `projLineEtaleH1GmEquivInt A` sends `1` to `twistingEtaleClass A`. -/
@[simp] theorem projLineEtaleH1GmEquivInt_one (A : Type u) [CommRing A] [IsLocalRing A] :
    projLineEtaleH1GmEquivInt A 1 = twistingEtaleClass A :=
  gmH1EquivZMultBC_one (projectiveLine A) (twistingEtaleClass A) _

/-- Base-change naturality of `projLineEtaleH1GmEquivInt` along `φ : A →+* B`. -/
theorem projLineEtaleH1GmEquivInt_pullback {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) (m : ℤ) :
    smallEtaleGmCohomologyPullback (projectiveLineMap φ) 1 (projLineEtaleH1GmEquivInt A m) =
      projLineEtaleH1GmEquivInt B m :=
  map_addEquiv_int_eqBC (smallEtaleGmCohomologyPullback (projectiveLineMap φ) 1)
    (projLineEtaleH1GmEquivInt A) (projLineEtaleH1GmEquivInt B)
    ((congrArg (smallEtaleGmCohomologyPullback (projectiveLineMap φ) 1)
      (projLineEtaleH1GmEquivInt_one A)).trans <|
      (by
        have h := zariskiToEtaleLerayEdge_gm_pullback (projectiveLineMap φ) 1
          (twistingZariskiClass A)
        rw [twistingZariskiClass_pullback φ] at h; exact h :
        smallEtaleGmCohomologyPullback (projectiveLineMap φ) 1 (twistingEtaleClass A) =
          twistingEtaleClass B).trans (projLineEtaleH1GmEquivInt_one B).symm) m

/-- **Unconditional vanishing `H¹_ét(ℙ¹_A, μ_n^{⊗ r}) = 0`** over strictly Henselian local `A`. -/
theorem subsingleton_projLine_H1_muTensor_uncond (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H 1) :=
  subsingleton_projectiveLine_H1_muTensor A hn r (zariskiToEtale_surj_projLineBC A)

private theorem projLineSpecH1_bijSpecBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (pbMuSpecBC (projectiveLineClosedFiber A) n r 1) := by
  let k := IsLocalRing.ResidueField A; have := isSepClosed_residueField_fieldBC k
  exact pb_bij_subSpecBC _ n r 1 (subsingleton_projLine_H1_muTensor_uncond A hn r)
    (subsingleton_projLine_H1_muTensor_uncond k (isUnit_nat_mapBC (IsLocalRing.residue A) hn) r)

/-- **Unconditional degree-`1` base change** `H¹(ℙ¹_A, μ_n^{⊗ r}) ≃+ H¹(ℙ¹_k, μ_n^{⊗ r})`. -/
def projLineSpecH1Equiv (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    (smallEtaleMuTensor (projectiveLine A) n r).H 1 ≃+
      (smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H 1 :=
  pbMuEquivSpecBC (projectiveLineClosedFiber A) n r 1 (projLineSpecH1_bijSpecBC A hn r)

/-- Evaluation of `projLineSpecH1Equiv` as closed-fiber restriction. -/
@[simp] theorem projLineSpecH1Equiv_apply (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ)
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H 1) :
    projLineSpecH1Equiv A hn r x = smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber
      A) n r 1 x := pbMuEquivSpecBC_apply (projectiveLineClosedFiber A) n r 1 _ x

/-- **Every `μ_n`-torsor on `(ℙ¹_A)_ét` is trivial** over strictly Henselian local `A`. -/
theorem subsingleton_projLine_muTorsors_of_strictlyHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) :
    Subsingleton (Sheaf.NonabelianH1 ((abelianSheafToGrpSheaf
      (projectiveLine A).smallEtaleTopology).obj ((projectiveLine A).smallEtaleMu n))) := by
  have := subsingleton_projLine_H1_muTensor_uncond A hn 1
  have : Subsingleton (((projectiveLine A).smallEtaleMu n).H 1) :=
    (sheafH_iso_bijectiveBC (smallEtaleMuTensorOneIso (projectiveLine A) n).inv 1).1.subsingleton
  exact (Sheaf.NonabelianH1.equivSheafH ((projectiveLine A).smallEtaleMu n)).injective.subsingleton

private lemma chernTwist_injW (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Injective (chernTwistSpecBC A n (isUnit_nat_projectiveLine hn) s) :=
  chernTwistMap_injective A hn s (zariskiToEtale_surj_projLineBC A)

/-- **Unconditional injectivity of `chernTwistMap`** over strictly Henselian local `A`. -/
theorem chernTwistMap_injective_uncond (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Injective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) :=
  chernTwistMap_injective A hn s (zariskiToEtale_surj_projLineBC A)

/-- **Exact Kummer `n`-torsion / `n`-cotorsion vanishing criterion on any scheme `X`**. -/
theorem subsingleton_H_succ_smallEtaleMu_iff_nsmul (X : Scheme.{u}) (n : ℕ)
    (hn : IsUnit (n : Γ(X, ⊤))) (q : ℕ) :
    Subsingleton ((X.smallEtaleMu n).H (q + 1)) ↔
      Function.Surjective (fun x : X.smallEtaleGm.H q ↦ n • x) ∧
      Function.Injective (fun x : X.smallEtaleGm.H (q + 1) ↦ n • x) :=
  let ⟨δ, ι, h1, h2, h3⟩ := exists_kummer_exact_seqBC X n hn q
  subsingleton_iff_exact_nsmulBC δ ι h1 h2 h3

private lemma chernTwist_bij_iffW (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Bijective (chernTwistSpecBC A n (isUnit_nat_projectiveLine hn) s) ↔
      ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0 := by
  let X := projectiveLine A; have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨δ, ι, h1, h2, h3⟩ := exists_kummer_exact_seqBC X n (isUnit_nat_projectiveLine hn) 1
  obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
  obtain ⟨eSh⟩ := exists_smallEtaleMuTensor_iso_muBC A hn (s + 1)
  exact chernTwist_bijective_iff_torsionFreeBC (projLineEtaleH1GmEquivInt A) δ ι h1 h2 h3
    (muTensorGroupEquivZModBC A hn ζ hsep hpow s) (Sheaf.H.map eSh.hom 2)
    (sheafH_iso_bijectiveBC eSh.hom 2) (chernTwistSpecBC A n (isUnit_nat_projectiveLine hn) s)
    (chernTwist_injW A hn s)

/-- **Exact Kummer `n`-torsion criterion for `chernTwistMap` on `ℙ¹_A`**. -/
theorem chernTwistMap_bijective_iff_H2Gm_nTorsionFree (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) ↔
      ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0 := chernTwist_bij_iffW A hn s

/-- **Exact Kummer `n`-torsion / `n`-cotorsion criterion in degrees `q + 3 ≥ 3` on `ℙ¹_A`**. -/
theorem subsingleton_projLine_H_add_three_muTensor_iff (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r q : ℕ) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H (q + 3)) ↔
      Function.Surjective (fun x : (projectiveLine A).smallEtaleGm.H (q + 2) ↦ n • x) ∧
      Function.Injective (fun x : (projectiveLine A).smallEtaleGm.H (q + 3) ↦ n • x) := by
  obtain ⟨eSh⟩ := exists_smallEtaleMuTensor_iso_muBC A hn r
  have hBij := sheafH_iso_bijectiveBC eSh.hom (q + 3)
  exact Iff.trans ⟨fun _ ↦ hBij.1.subsingleton, fun _ ↦ hBij.2.subsingleton⟩
    (subsingleton_H_succ_smallEtaleMu_iff_nsmul (projectiveLine A) n
      (isUnit_nat_projectiveLine hn) (q + 2))

private lemma chernTwist_bij_sepW (k : Type u) [Field k] [IsSepClosed k] {n : ℕ}
    (hn : IsUnit (n : k)) (s : ℕ) :
    Function.Bijective (chernTwistSpecBC k n (isUnit_nat_projectiveLine hn) s) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have : IsSepClosed (IsLocalRing.ResidueField k) := isSepClosed_residueField_fieldBC k
  let e0 : ZMod n ≃+ muTensorGroup k n 0 :=
    ⟨⟨ULift.up, ULift.down, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let f2 := Sheaf.H.map (smallEtaleMuTensorOneIso (projectiveLine k) n).hom 2
  let e2 := projLineH2MuAddEquiv k n hn
  have hf2 := sheafH_iso_bijectiveBC (smallEtaleMuTensorOneIso (projectiveLine k) n).hom 2
  have hψBij := Finite.injective_iff_bijective.mp
    (e2.injective.comp (hf2.1.comp ((chernTwist_injW k hn 0).comp e0.injective)))
  exact (chernTwist_bij_iffW k hn s).mpr ((chernTwist_bij_iffW k hn 0).mp
    (bijective_left_of_comp_eqBC (rfl : (e2 ∘ f2) ∘ chernTwistSpecBC k n _ 0 = _)
      (e2.bijective.comp hf2) (bijective_of_comp_eqBC
        (rfl : ((e2 ∘ f2) ∘ chernTwistSpecBC k n _ 0) ∘ e0 = _) e0.bijective hψBij)))

/-- **Unconditional bijectivity of `chernTwistMap`** over separably closed `k` (`n` invertible). -/
theorem chernTwistMap_bijective_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k] {n : ℕ}
    (hn : IsUnit (n : k)) (s : ℕ) :
    Function.Bijective (chernTwistMap k n (isUnit_nat_projectiveLine hn) s) :=
  chernTwist_bij_sepW k hn s

/-- **Unconditional bijectivity of `n • ·` on `H^{q+2}_ét(ℙ¹_k, 𝔾_m)`** over sep. closed `k`. -/
theorem bijective_nsmul_projLine_H_add_two_gm_of_isSepClosed (k : Type u) [Field k]
    [IsSepClosed k] {n : ℕ} (hn : IsUnit (n : k)) (q : ℕ) :
    Function.Bijective (fun x : (projectiveLine k).smallEtaleGm.H (q + 2) ↦ n • x) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have : IsSepClosed (IsLocalRing.ResidueField k) := isSepClosed_residueField_fieldBC k
  have hVan (d : ℕ) := (subsingleton_H_succ_smallEtaleMu_iff_nsmul (projectiveLine k) n
    (isUnit_nat_projectiveLine hn) (d + 2)).mp
    (subsingleton_projLine_H_mu_of_ne_zero_ne_two k n hn (by omega) (by omega))
  exact ⟨match q with
    | 0 => injective_nsmul_of_torsionFreeBC ((chernTwist_bij_iffW k hn 0).mp
        (chernTwist_bij_sepW k hn 0))
    | d + 1 => (hVan d).2, (hVan q).1⟩

private lemma projLineSpecH2_bij_iffW (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (pbMuSpecBC (projectiveLineClosedFiber A) n r 2) ↔
      ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0 := by
  let k := IsLocalRing.ResidueField A; have hnk := isUnit_nat_mapBC (IsLocalRing.residue A) hn
  have : IsSepClosed (IsLocalRing.ResidueField k) := isSepClosed_residueField_fieldBC k
  have hSucc (s : ℕ) : Function.Bijective (pbMuSpecBC (projectiveLineClosedFiber A) n (s + 1) 2) ↔
      ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0 :=
    (bijective_left_iff_of_squareBC (chernTwist_pbW (IsLocalRing.residue A) n
      (isUnit_nat_projectiveLine hn) (isUnit_nat_projectiveLine hnk) s)
      (muTensorGroupResidueEquiv A hn s).bijective (chernTwist_bij_sepW k hnk s)).trans
      (chernTwist_bij_iffW A hn s)
  cases r with
  | succ s => exact hSucc s
  | zero =>
    obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
    let ζk := restrictRootsOfUnity (IsLocalRing.residue A) n ζ
    have := isIso_muTensorZeroToOneBC (projectiveLine A ↘ Spec (.of A)) hn ζ hsep hpow
    have := isIso_muTensorZeroToOne_mapBC (IsLocalRing.residue A)
      (projectiveLine k ↘ Spec (.of k)) hn ζ hsep
    exact (bijective_iff_of_iso_squareBC (muTensorZeroToOne_pullbackBC (IsLocalRing.residue A)
        (projectiveLineClosedFiber A) _ _ (projectiveLineMap_comp_over _) ζ 2)
      (sheafH_iso_bijectiveBC (muTensorZeroToOneBC (projectiveLine A ↘ Spec (.of A)) ζ) 2)
      (sheafH_iso_bijectiveBC (muTensorZeroToOneBC (projectiveLine k ↘ Spec (.of k)) ζk) 2)).trans
      (hSucc 0)

/-- **Exact degree-`2` proper base change criterion on `ℙ¹_A`** (`H²_ét(ℙ¹_A, 𝔾_m)[n] = 0`). -/
theorem projLineSpecH2_bijective_iff_H2Gm_nTorsionFree (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r 2) ↔
      ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0 := projLineSpecH2_bij_iffW A hn r

private lemma projLineSpecH_localHom_commW {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing A] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsSepClosed (IsLocalRing.ResidueField B)] (φ : A →+* B) [IsLocalHom φ] {n : ℕ}
    (hnA : IsUnit (n : A)) (hTorsA : ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0)
    (r q : ℕ) (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    pbMuSpecBC (projectiveLineClosedFiber B) n r q (pbMuSpecBC (projectiveLineMap φ) n r q x) =
      pbMuSpecBC (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r q
        (pbMuSpecBC (projectiveLineClosedFiber A) n r q x) := by
  let kB := IsLocalRing.ResidueField B; have hnB := isUnit_nat_mapBC φ hnA
  have hnkB := isUnit_nat_mapBC (IsLocalRing.residue B) hnB
  have : IsSepClosed (IsLocalRing.ResidueField kB) := isSepClosed_residueField_fieldBC kB
  have hres : (IsLocalRing.residue B).comp φ = (IsLocalRing.ResidueField.map φ).comp
      (IsLocalRing.residue A) := RingHom.ext fun a ↦ (IsLocalRing.ResidueField.map_residue φ a).symm
  revert x; refine nat_cases_fourBC (P := fun q ↦ ∀ x : (smallEtaleMuTensor (projectiveLine A) n
      r).H q, pbMuSpecBC (projectiveLineClosedFiber B) n r q (pbMuSpecBC (projectiveLineMap φ) n r q
        x) = pbMuSpecBC (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r q
          (pbMuSpecBC (projectiveLineClosedFiber A) n r q x))
    (fun x ↦ square_comm_of_surjBC (muH0_bijW A hnA r).2
      (muH0_pbW φ _ _ _ (projectiveLineMap_comp_over _) n r)
      (muH0_pbW (IsLocalRing.residue B) _ _ _ (projectiveLineMap_comp_over _) n r)
      (muH0_pbW (IsLocalRing.residue A) _ _ _ (projectiveLineMap_comp_over _) n r)
      (muH0_pbW (IsLocalRing.ResidueField.map φ) _ _ _ (projectiveLineMap_comp_over _) n r)
      (muTensorGroupMap_squareBC hres n r) x)
    (fun _ ↦ (subsingleton_projLine_H1_muTensor_uncond kB hnkB r).elim _ _)
    (fun x ↦ by
      have hsucc (s : ℕ) (z : (smallEtaleMuTensor (projectiveLine A) n (s + 1)).H 2) :
          pbMuSpecBC (projectiveLineClosedFiber B) n (s + 1) 2 (pbMuSpecBC (projectiveLineMap φ) n
            (s + 1) 2 z) = pbMuSpecBC (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n (s + 1)
              2 (pbMuSpecBC (projectiveLineClosedFiber A) n (s + 1) 2 z) :=
        have hnkA := isUnit_nat_mapBC (IsLocalRing.residue A) hnA
        square_comm_of_surjBC ((chernTwist_bij_iffW A hnA s).mpr hTorsA).2
          (chernTwist_pbW φ n (isUnit_nat_projectiveLine hnA) (isUnit_nat_projectiveLine hnB) s)
          (chernTwist_pbW (IsLocalRing.residue B) n (isUnit_nat_projectiveLine hnB)
            (isUnit_nat_projectiveLine hnkB) s) (chernTwist_pbW (IsLocalRing.residue A) n
            (isUnit_nat_projectiveLine hnA) (isUnit_nat_projectiveLine hnkA) s)
          (chernTwist_pbW (IsLocalRing.ResidueField.map φ) n (isUnit_nat_projectiveLine hnkA)
            (isUnit_nat_projectiveLine hnkB) s) (muTensorGroupMap_squareBC hres n s) z
      cases r with | succ s => exact hsucc s x | zero =>
        obtain ⟨ζ, hsep, -⟩ := exists_primitiveRoot_of_strictlyHenselian A hnA
        let kA := IsLocalRing.ResidueField A; let πA := projectiveLine A ↘ Spec (.of A)
        let πB := projectiveLine B ↘ Spec (.of B); let πkA := projectiveLine kA ↘ Spec (.of kA)
        let πkB := projectiveLine kB ↘ Spec (.of kB); let φk := IsLocalRing.ResidueField.map φ
        let ζkB := restrictRootsOfUnity (IsLocalRing.residue B) n (restrictRootsOfUnity φ n ζ)
        have hL : restrictRootsOfUnity ((IsLocalRing.residue B).comp φ) n ζ = ζkB :=
          Subtype.ext <| Units.ext rfl
        have hζeq : restrictRootsOfUnity φk n (restrictRootsOfUnity (IsLocalRing.residue A) n ζ) =
            ζkB := Subtype.ext <| Units.ext <| IsLocalRing.ResidueField.map_residue φ _
        have : IsIso (muTensorZeroToOneBC πkB ζkB) :=
          hL ▸ isIso_muTensorZeroToOne_mapBC ((IsLocalRing.residue B).comp φ) πkB hnA ζ hsep
        exact square_comm_of_inj_conjBC (sheafH_iso_bijectiveBC (muTensorZeroToOneBC πkB ζkB) 2).1
          (muTensorZeroToOne_pullbackBC (IsLocalRing.residue B) (projectiveLineClosedFiber B) πkB πB
            (projectiveLineMap_comp_over _) (restrictRootsOfUnity φ n ζ) 2)
          (muTensorZeroToOne_pullbackBC φ (projectiveLineMap φ) πB πA
            (projectiveLineMap_comp_over _) ζ 2)
          (hζeq ▸ muTensorZeroToOne_pullbackBC φk (projectiveLineMap φk) πkB πkA
            (projectiveLineMap_comp_over _) (restrictRootsOfUnity (IsLocalRing.residue A) n ζ) 2)
          (muTensorZeroToOne_pullbackBC (IsLocalRing.residue A) (projectiveLineClosedFiber A) πkA πA
            (projectiveLineMap_comp_over _) ζ 2) (hsucc 0) x)
    (fun d _ ↦ by
      have : NeZero n := ⟨by rintro rfl; simp at hnkB⟩
      obtain ⟨eSh⟩ := exists_smallEtaleMuTensor_iso_muBC kB hnkB r
      have := subsingleton_projLine_H_mu_of_ne_zero_ne_two kB n hnkB (q := d + 3) (by omega)
        (by omega)
      exact (sheafH_iso_bijectiveBC eSh.inv (d + 3)).1.subsingleton.elim _ _) q

/-- **All-degree local-homomorphism naturality of closed-fiber restriction** on `ℙ¹`. -/
theorem projLineSpecH_localHom_comm {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing A] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsSepClosed (IsLocalRing.ResidueField B)] (φ : A →+* B) [IsLocalHom φ] {n : ℕ}
    (hnA : IsUnit (n : A)) (hTorsA : ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0)
    (r q : ℕ) (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber B) n r q
        (smallEtaleMuTensorCohomologyPullback (projectiveLineMap φ) n r q x) =
      smallEtaleMuTensorCohomologyPullback (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r
        q (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q x) :=
  projLineSpecH_localHom_commW φ hnA hTorsA r q x
end UnconditionalLowerDegreeAndKummer
end PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange
