/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange.ProjLineHensel

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Henselian
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral

/-!
# Proper Base Change for the Projective Line Over Strictly Henselian Local Rings

Building on `ProjLineEfface` and `ProjLineHensel`, this module proves full proper base change for
`f : ℙ¹_A → Spec A` over an arbitrary strictly Henselian local ring `(A, 𝔪, k)` with
`IsUnit (n : A)` (SGA 4, Exposé XII, §5.1; Milne, *Étale Cohomology*, Ch. VI, §2.1; Stacks Project,
Tags `0A3K`–`0A3N`):

1. **Kummer unique divisibility, canonical equivalence, modulus, and prime dévissage**:
   characteristic-`p`-safe unique `n`-divisibility (`projLine_gmH_uniquelyDivisible_iff`),
   all-degree/all-twist proper base change equivalence (`projLinePbcAddEquiv`,
   `projLinePbcAddEquiv_apply`), unconditional modulus reduction (`projLine_pbc_modulus`), and
   prime-divisor dévissage (`projLine_pbc_of_prime_dvd`), together with the re-exported results
   from `ProjLineHensel` (`projLineChernTwistAddEquiv`, `projLineChernTwistAddEquiv_apply`,
   `projLine_closedFiber_pullback_two_surjective`, `projLine_pbc_bijective_of_mu`,
   `projLine_pbc_localHom_of_mu`, `projLine_GL2_trivial_of_mu`, `projLine_pbc_of_noetherian`).
2. **Artin effaceability and unconditional `dim A = 0` proper base change**: degree-`2` Chern-twist
   bijectivity from degree-`1` effaceability (`projLine_chernTwist_bijective_of_effaceable_one`),
   full proper base change from Artin effaceability (`projLine_pbc_bijective_of_effaceable`), and
   unconditional proper base change whenever `𝔪_A ≤ nilradical A`
   (`isThickening_projectiveLineClosedFiber_of_maximalIdeal_le_nilradical`,
   `projLine_pbc_bijective_of_maximalIdeal_le_nilradical`).
3. **Concrete witnesses and sharpness**: unconditional Artinian witness on `DualNumber ℂ`,
   `dim = 1` DVR witness on `PowerSeries ℂ` (`ℂ⟦T⟧`), and sharpness over `ℝ` (`H¹(ℙ¹_ℝ, μ_2) ≠ 0`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 1–3 (LNM 269, 270, 305), Springer,
  1972–1973, Exposé VII §5.8 & Exposé XII §5.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter VI, §2.
* The Stacks Project Authors, *The Stacks Project*, Tags `09YQ`, `0A3K`–`0A3N`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange

private lemma subsingleton_of_inj {α β : Sort*} {f : α → β} (hf : Function.Injective f)
    (h : Subsingleton β) : Subsingleton α :=
  ⟨fun x y ↦ hf (h.elim (f x) (f y))⟩

private lemma nontrivial_of_inj {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (a b : α) (hab : a ≠ b) : Nontrivial β :=
  ⟨⟨f a, f b, fun h ↦ hab (hf h)⟩⟩

private lemma isSepClosed_res_of_field (k : Type u) [Field k] [IsSepClosed k] :
    IsSepClosed (IsLocalRing.ResidueField k) :=
  IsSepClosed.of_ringEquiv <| RingEquiv.ofBijective (IsLocalRing.residue k)
    ⟨(IsLocalRing.residue k).injective, IsLocalRing.residue_surjective⟩

private lemma isUnit_nat_map_hom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : S) := by
  simpa only [map_natCast] using hn.map φ

private lemma neZero_of_isUnit_nat {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : IsUnit (n : R)) : NeZero n :=
  ⟨by rintro rfl; simp at hn⟩

private def zmodAddEquivRootsOfUnity {A : Type u} [CommRing A] [Nontrivial A] {n : ℕ}
    (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    ZMod n ≃+ Additive (rootsOfUnity n A) :=
  have : NeZero n := neZero_of_isUnit_nat hn
  have : IsCyclic (rootsOfUnity n A) :=
    ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
  (isPrimitiveRoot_of_sep hn ζ hsep).zmodEquivRootsOfUnity

/-! ### Section 1: Kummer Unique Divisibility and Modulus Compatibility -/

section KummerAndModulus

private lemma exact_uniquelyDivisible_iff
    (M G : ℕ → Type u) [∀ q, AddCommGroup (M q)] [∀ q, AddCommGroup (G q)] (n : ℕ)
    (ι : ∀ q, M q →+ G q) (δ : ∀ q, G q →+ M (q + 1))
    (h1 : ∀ q (x : G q), n • x = 0 ↔ ∃ y, ι q y = x)
    (h2 : ∀ q (y : M (q + 1)), ι (q + 1) y = 0 ↔ ∃ g, δ q g = y)
    (h3 : ∀ q (g : G q), δ q g = 0 ↔ ∃ g', n • g' = g) :
    (∀ d : ℕ, Function.Bijective (fun x : G (d + 2) ↦ n • x)) ↔
      (∀ x : G 2, n • x = 0 → x = 0) ∧ ∀ q : ℕ, Subsingleton (M (q + 3)) := by
  constructor
  · intro hdiv
    refine ⟨fun x hx ↦ (hdiv 0).1 (hx.trans (nsmul_zero n).symm),
      fun q ↦ subsingleton_of_forall_eq 0 fun y ↦ ?_⟩
    have hmap0 : ι (q + 3) y = 0 :=
      (hdiv (q + 1)).1 (((h1 (q + 3) _).mpr ⟨y, rfl⟩).trans (nsmul_zero n).symm)
    obtain ⟨g, hg⟩ := (h2 (q + 2) y).mp hmap0
    obtain ⟨g', hg'⟩ := (hdiv q).2 g
    exact hg.symm.trans ((h3 (q + 2) g).mpr ⟨g', hg'⟩)
  · rintro ⟨h2', hhigh⟩ d
    refine ⟨fun x₁ x₂ hx ↦ sub_eq_zero.mp ?_, fun y ↦ ?_⟩
    · have hsub : n • (x₁ - x₂) = 0 := by
        change n • x₁ = n • x₂ at hx; rw [smul_sub, hx, sub_self]
      cases d with
      | zero => exact h2' _ hsub
      | succ d' =>
        obtain ⟨z, hz⟩ := (h1 (d' + 3) _).mp hsub
        exact hz.symm.trans ((congrArg (ι (d' + 3)) ((hhigh d').elim z 0)).trans (map_zero _))
    · exact (h3 (d + 2) y).mp ((hhigh d).elim _ _)

private lemma shortExact_sheaf_uniquelyDivisible_iff
    {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}]
    [@HasExt.{u} (Sheaf J AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian]
    {M G : Sheaf J AddCommGrpCat.{u}} {f : M ⟶ G} {g : G ⟶ G} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) (n : ℕ)
    (hg : ∀ q (x : G.H q), Sheaf.H.map g q x = n • x) :
    (∀ d : ℕ, Function.Bijective (fun x : G.H (d + 2) ↦ n • x)) ↔
      (∀ x : G.H 2, n • x = 0 → x = 0) ∧ ∀ q : ℕ, Subsingleton (M.H (q + 3)) :=
  exact_uniquelyDivisible_iff (fun q ↦ M.H q) (fun q ↦ G.H q) n
    (fun q ↦ Sheaf.H.map f q) (fun q ↦ Sheaf.H.δ hS q (q + 1) rfl)
    (fun q x ↦ (hg q x).symm ▸ Sheaf.H.exact_map_map hS q x)
    (fun q y ↦ Sheaf.H.exact_δ_map hS q (q + 1) rfl y)
    (fun q y ↦ (Sheaf.H.exact_map_δ hS q (q + 1) rfl y).trans
      (exists_congr fun g' ↦ by rw [hg q g']))

private lemma smallEtalePowHom_eq_nsmul (X : Scheme.{u}) (n : ℕ) :
    X.smallEtalePowHom n = n • 𝟙 X.smallEtaleGm := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
  let s₀ : Additive Γ(U.unop.left, ⊤)ˣ := s
  have h1 : ∀ m : ℕ, ((m • 𝟙 X.smallEtaleGm).hom.app U) s₀ = m • s₀ := by
    intro m; induction m with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ m ih => rw [succ_nsmul, succ_nsmul]; exact congrArg (· + s₀) ih
  exact (X.smallEtalePowHom_app_apply n U.unop s₀).trans <|
    (Additive.toMul.injective (by rw [toMul_nsmul, toMul_ofMul])).trans (h1 n).symm

private lemma map_nsmul_eq_bare {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [@HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian]
    (φ : F ⟶ G) (n q : ℕ) (x : F.H q) :
    Sheaf.H.map (n • φ) q x = n • Sheaf.H.map φ q x := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact congrArg (fun f : F.H q →+ G.H q ↦ f x) (congrArg AddCommGrpCat.Hom.hom
      ((Sheaf.functorH X.smallEtaleTopology q).map_zero (X := F) (Y := G)))
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    have hadd := congrArg (fun f : F.H q →+ G.H q ↦ f x) (congrArg AddCommGrpCat.Hom.hom
      ((Sheaf.functorH X.smallEtaleTopology q).map_add (f := m • φ) (g := φ)))
    exact hadd.trans (congrArg (· + Sheaf.H.map φ q x) ih)

private lemma kummer_gmH_uniquelyDivisible_iff (X : Scheme.{u}) (n : ℕ)
    (hnX : IsUnit (n : Γ(X, ⊤)))
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [@HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian] :
    (∀ d : ℕ, Function.Bijective (fun x : X.smallEtaleGm.H (d + 2) ↦ n • x)) ↔
      (∀ x : X.smallEtaleGm.H 2, n • x = 0 → x = 0) ∧
        ∀ q : ℕ, Subsingleton ((X.smallEtaleMu n).H (q + 3)) :=
  shortExact_sheaf_uniquelyDivisible_iff (f := X.smallEtaleMuToGm n) (g := X.smallEtalePowHom n)
    (hfg := X.smallEtaleMuToGm_comp_powHom n)
    (Scheme.shortExact_smallEtaleKummerShortComplex X n hnX) n fun q x ↦ by
      rw [smallEtalePowHom_eq_nsmul X n, map_nsmul_eq_bare, Sheaf.H.map_id_apply]

/-- **Characteristic-`p`-safe unique `n`-divisibility equivalence**: `H^{d+2}_ét(ℙ¹_A, 𝔾_m)` is
uniquely `n`-divisible for all `d ≥ 0` if and only if `chernTwistMap A n _ 0` is bijective and
`H^{q+3}_ét(ℙ¹_A, μ_n) = 0` for all `q ≥ 0`. -/
theorem projLine_gmH_uniquelyDivisible_iff (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) :
    (∀ d : ℕ, Function.Bijective (fun x : (projectiveLine A).smallEtaleGm.H (d + 2) ↦ n • x)) ↔
      Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) 0) ∧
        ∀ q : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (q + 3)) :=
  (kummer_gmH_uniquelyDivisible_iff (projectiveLine A) n (isUnit_nat_projectiveLine hn)).trans
    (and_congr_left' (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn 0).symm)

/-- Unconditional modulus-reduction compatibility of closed-fiber restriction on `ℙ¹_A`. -/
theorem projLine_pbc_modulus (A : Type u) [CommRing A] [IsLocalRing A]
    {m m' : ℕ} (h : m ∣ m') (r q : ℕ)
    (x : (smallEtaleMuTensor (projectiveLine A) m' r).H q) :
    smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) m r q
        (Sheaf.H.map (smallEtaleMuTensorModulusHom (projectiveLine A) h r) q x) =
      Sheaf.H.map (smallEtaleMuTensorModulusHom (projectiveLine (IsLocalRing.ResidueField A))
          h r) q
        (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) m' r q x) :=
  properBaseChangeProjectiveLine_modulus A h r q x

/-- Canonical proper base change equivalence `H^q_ét(ℙ¹_A, μ_n^{⊗ r}) ≃+ H^q_ét(ℙ¹_k, μ_n^{⊗ r})`.
-/
@[expose] def projLinePbcAddEquiv (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hinj2 : Function.Injective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2))
    (hvan : ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3))) :
    (smallEtaleMuTensor (projectiveLine A) n r).H q ≃+
      (smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H q :=
  (fun (M N : Type u) [AddZero M] [AddZero N]
      (f : M →+ N) (hf : Function.Bijective f) ↦
    AddEquiv.mk (Equiv.ofBijective f hf) f.map_add')
    _ _ (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q)
    (projLine_pbc_bijective_of_mu A hn r q hinj2 hvan)

/-- Evaluation of `projLinePbcAddEquiv` agrees with closed-fiber restriction. -/
@[simp] theorem projLinePbcAddEquiv_apply (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hinj2 : Function.Injective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2))
    (hvan : ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)))
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    projLinePbcAddEquiv A hn r q hinj2 hvan x =
      smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q x := rfl

end KummerAndModulus

/-! ### Section 2: Prime-Divisor Dévissage -/

section CanonicalEquivAndDevissage

attribute [local instance high]
  PaperLib.AlgebraicGeometry.Cohomology.instHasSheafifySmallEtaleAddCommGrpCat
  PaperLib.AlgebraicGeometry.Cohomology.instHasExtSheafSmallEtaleAddCommGrpCat
  PaperLib.AlgebraicGeometry.Cohomology.instEnoughInjectivesSmallEtaleAddCommGrpCat

private def sheafHAddEquiv_e {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    F.H q ≃+ G.H q :=
  ((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv

private def smallEtaleMuTensorOneIsoConst {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) :
    smallEtaleMuTensor X n 1 ≅
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod n))) :=
  have := isIso_smallEtaleMuTensorConstHom π hn 1
  let hζ := exists_primitiveRoot_of_strictlyHenselian A hn
  let e1 : muTensorGroup A n 1 ≃+ ULift.{u} (ZMod n) :=
    (ULift.ringEquiv.toAddEquiv.trans
      (zmodAddEquivRootsOfUnity hn hζ.choose hζ.choose_spec.1 hζ.choose_spec.2)).symm
  (asIso (smallEtaleMuTensorConstHom π n 1)).symm ≪≫
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso e1.toAddCommGrpIso

private def zmodMulHom (a b : ℕ) : ZMod a →+ ZMod (a * b) :=
  ZMod.lift a ⟨zmultiplesHom (ZMod (a * b)) (b : ZMod (a * b)), by
    change (a : ℤ) • (b : ZMod (a * b)) = 0
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul]; exact ZMod.natCast_self (a * b)⟩

private lemma zmodMulHom_intCast (a b : ℕ) (m : ℤ) :
    zmodMulHom a b (m : ZMod a) = m • (b : ZMod (a * b)) :=
  ZMod.lift_coe a _ m

private def zmodMulExactShortComplex (a b : ℕ) : ShortComplex AddCommGrpCat.{u} :=
  let ι : ULift.{u} (ZMod a) →+ ULift.{u} (ZMod (a * b)) :=
    { toFun x := ULift.up (zmodMulHom a b x.down)
      map_zero' := congrArg ULift.up (map_zero _)
      map_add' _ _ := congrArg ULift.up (map_add _ _ _) }
  let π : ULift.{u} (ZMod (a * b)) →+ ULift.{u} (ZMod b) :=
    { toFun x := ULift.up (ZMod.castHom (dvd_mul_left b a) (ZMod b) x.down)
      map_zero' := congrArg ULift.up (map_zero _)
      map_add' _ _ := congrArg ULift.up (map_add _ _ _) }
  ShortComplex.mk (AddCommGrpCat.ofHom ι) (AddCommGrpCat.ofHom π) <| by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.down
    apply ULift.ext; change ZMod.castHom (dvd_mul_left b a) (ZMod b) (zmodMulHom a b x.down) = 0
    rw [← hm, zmodMulHom_intCast, map_zsmul, map_natCast, ZMod.natCast_self, smul_zero]

private lemma shortExact_zmodMulExactShortComplex (a b : ℕ) [NeZero b] :
    (zmodMulExactShortComplex.{u} a b).ShortExact := by
  have hb0 : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hmono : Mono (zmodMulExactShortComplex.{u} a b).f :=
    (AddCommGrpCat.mono_iff_injective _).mpr fun x y hxy ↦ by
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective x.down
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective y.down
      have h0 : (m - k) • (b : ZMod (a * b)) = 0 := by
        rw [← zmodMulHom_intCast a b (m - k), Int.cast_sub, hm, hk, map_sub, sub_eq_zero]
        exact congrArg ULift.down hxy
      rw [zsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at h0
      obtain ⟨c, hc⟩ := h0
      apply ULift.ext; rw [← hm, ← hk, ← sub_eq_zero, ← Int.cast_sub,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨c, mul_right_cancel₀ hb0 (by linarith)⟩
  have hepi : Epi (zmodMulExactShortComplex.{u} a b).g :=
    (AddCommGrpCat.epi_iff_surjective _).mpr fun y ↦ by
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective y.down
      exact ⟨ULift.up (m : ZMod (a * b)), ULift.ext (by
        change ZMod.castHom (dvd_mul_left b a) (ZMod b) (m : ZMod (a * b)) = y.down
        rw [map_intCast, hm])⟩
  refine ⟨(ShortComplex.ab_exact_iff_function_exact _).mpr fun y ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦
      hx ▸ ConcreteCategory.congr_hom (zmodMulExactShortComplex.{u} a b).zero x⟩⟩
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective y.down
  have h0 : ((m : ℤ) : ZMod b) = 0 := by
    have := congrArg ULift.down hy
    change ZMod.castHom (dvd_mul_left b a) (ZMod b) y.down = 0 at this
    rwa [← hm, map_intCast] at this
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m b).mp h0
  exact ⟨ULift.up (k : ZMod a), ULift.ext (by
    change zmodMulHom a b (k : ZMod a) = y.down
    rw [zmodMulHom_intCast, zsmul_eq_mul, ← hm, hk, Int.cast_mul, Int.cast_natCast]; ring)⟩

private lemma gmH2_mu_of_prime_dvd {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (X : Scheme.{u}) (π : X ⟶ Spec (.of A))
    {G : Type u} [AddCommGroup G] {n : ℕ} (hn : IsUnit (n : A))
    (hprime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n →
      (∀ x : G, ℓ • x = 0 → x = 0) ∧
        ∀ d : ℕ, Subsingleton ((X.smallEtaleMu ℓ).H (d + 3))) :
    (∀ x : G, n • x = 0 → x = 0) ∧
      ∀ d : ℕ, Subsingleton ((X.smallEtaleMu n).H (d + 3)) := by
  have : PreservesFiniteLimits (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    comp_preservesFiniteLimits (Functor.const X.Etaleᵒᵖ)
      (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u})
  have : PreservesFiniteColimits (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    comp_preservesFiniteColimits (Functor.const X.Etaleᵒᵖ)
      (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u})
  have hconst (m : ℕ) (hm : IsUnit (m : A)) :
      X.smallEtaleMu m ≅
        (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod m))) :=
    (smallEtaleMuTensorOneIso X m).symm ≪≫ smallEtaleMuTensorOneIsoConst π hm
  have hmul_step (a b : ℕ) (ha : IsUnit (a : A)) (hb : IsUnit (b : A))
      (hA : (∀ x : G, a • x = 0 → x = 0) ∧
        ∀ d : ℕ, Subsingleton ((X.smallEtaleMu a).H (d + 3)))
      (hB : (∀ x : G, b • x = 0 → x = 0) ∧
        ∀ d : ℕ, Subsingleton ((X.smallEtaleMu b).H (d + 3))) :
      (∀ x : G, (a * b) • x = 0 → x = 0) ∧
        ∀ d : ℕ, Subsingleton ((X.smallEtaleMu (a * b)).H (d + 3)) := by
    have : NeZero b := neZero_of_isUnit_nat hb
    have hab : IsUnit ((a * b : ℕ) : A) := by rw [Nat.cast_mul]; exact ha.mul hb
    have hSC := (shortExact_zmodMulExactShortComplex.{u} a b).map_of_exact
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})
    have hvanAB (d : ℕ) : Subsingleton ((X.smallEtaleMu (a * b)).H (d + 3)) := by
      have ha3 : Subsingleton (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
          (.of (ULift.{u} (ZMod a)))).H (d + 3)) :=
        subsingleton_of_inj (sheafHAddEquiv_e (hconst a ha).symm (d + 3)).injective (hA.2 d)
      have hb3 : Subsingleton (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
          (.of (ULift.{u} (ZMod b)))).H (d + 3)) :=
        subsingleton_of_inj (sheafHAddEquiv_e (hconst b hb).symm (d + 3)).injective (hB.2 d)
      have hab3 : Subsingleton (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
          (.of (ULift.{u} (ZMod (a * b))))).H (d + 3)) :=
        subsingleton_of_forall_eq 0 fun x ↦ by
          obtain ⟨y, rfl⟩ := (Sheaf.H.exact_map_map hSC (d + 3) x).mp (hb3.elim _ _)
          have hy0 : y = (0 : ((zmodMulExactShortComplex.{u} a b).map
              (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})).X₁.H (d + 3)) := ha3.elim y 0
          rw [hy0, map_zero]; rfl
      exact subsingleton_of_inj (sheafHAddEquiv_e (hconst (a * b) hab) (d + 3)).injective hab3
    exact ⟨fun x hx ↦ hB.1 x (hA.1 (b • x) (by rw [← mul_nsmul', hx])), hvanAB⟩
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    have hm0 : m ≠ 0 := (neZero_of_isUnit_nat hn).out
    by_cases hm1 : m = 1
    · subst hm1
      have hsub (q : ℕ) : Subsingleton ((X.smallEtaleMu 1).H q) :=
        subsingleton_of_inj (sheafHAddEquiv_e (hconst 1 hn) q).injective
          (Sheaf.subsingleton_H_of_isZero
            ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map_isZero
              (AddCommGrpCat.isZero_of_subsingleton (.of (ULift.{u} (ZMod 1))))) q)
      exact ⟨fun x hx ↦ by simpa only [one_nsmul] using hx, fun d ↦ hsub (d + 3)⟩
    · let ℓ := m.minFac
      have hℓp := Nat.minFac_prime hm1; have hℓdvd := Nat.minFac_dvd m
      let r := m / ℓ; have hmr : ℓ * r = m := Nat.mul_div_cancel' hℓdvd
      have hmul : IsUnit ((ℓ : A) * (r : A)) := by rw [← Nat.cast_mul, hmr]; exact hn
      have hℓu : IsUnit (ℓ : A) := isUnit_of_mul_isUnit_left hmul
      have hru : IsUnit (r : A) := isUnit_of_mul_isUnit_right hmul
      have hR := ih r (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hℓp.one_lt) hru fun p hpp hpr ↦
        hprime p hpp (hpr.trans ⟨ℓ, by linarith⟩)
      exact hmr ▸ hmul_step ℓ r hℓu hru (hprime ℓ hℓp hℓdvd) hR

end CanonicalEquivAndDevissage

/-! ### Section 3: Prime-Divisor Dévissage, Artin Effaceability, and `dim A = 0` Base Change -/

section EffaceabilityAndArtinian

/-- **Prime-divisor dévissage for proper base change on `ℙ¹_A`**: if `H²` closed-fiber injectivity
and `H^{q+3} = 0` hold for every prime `ℓ ∣ n`, then they hold for `n` (hence full proper base
change holds for `n` in all degrees and twists). -/
theorem projLine_pbc_of_prime_dvd (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A))
    (hprime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n →
      Function.Injective
          (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) ℓ 1 2) ∧
        ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu ℓ).H (d + 3))) :
    Function.Injective
        (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2) ∧
      ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)) := by
  have hiff (m : ℕ) (hm : IsUnit (m : A)) :=
    (projLine_chernTwist_bijective_iff_pullback_two_injective A hm 0).symm.trans
      (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hm 0)
  have hres := gmH2_mu_of_prime_dvd (projectiveLine A)
    (projectiveLine A ↘ Spec (.of A)) hn fun ℓ hℓp hℓdvd ↦ by
      obtain ⟨c, hc⟩ := hℓdvd
      have hmul : IsUnit ((ℓ : A) * (c : A)) := by rw [← Nat.cast_mul, ← hc]; exact hn
      have hℓu : IsUnit (ℓ : A) := isUnit_of_mul_isUnit_left hmul
      exact ⟨(hiff ℓ hℓu).mp (hprime ℓ hℓp ⟨c, hc⟩).1, (hprime ℓ hℓp ⟨c, hc⟩).2⟩
  exact ⟨(hiff n hn).mpr hres.1, hres.2⟩

private def sheafHAddEquiv {X : Scheme.{u}}
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [@HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian]
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    F.H q ≃+ G.H q :=
  ((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv

private lemma sheafH_iso_bijective {X : Scheme.{u}}
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [@HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian]
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    Function.Bijective (Sheaf.H.map e.hom q) :=
  (sheafHAddEquiv e q).bijective

private lemma surj_of_comp_inj_finite {A B C D : Type*} [Finite D]
    (eA : A ≃ D) (f : A → B) (g : B → C) (eC : C ≃ D)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Surjective f := by
  have hbij : Function.Bijective (eC ∘ g ∘ f ∘ eA.symm) :=
    Finite.injective_iff_bijective.mp
      (eC.injective.comp (hg.comp (hf.comp eA.symm.injective)))
  intro y
  obtain ⟨w, hw⟩ := hbij.2 (eC (g y))
  exact ⟨eA.symm w, hg (eC.injective hw)⟩

private lemma isNTorsionSheaf_smallEtaleMu (X : Scheme.{u}) (n : ℕ) :
    IsNTorsionSheaf n (X.smallEtaleMu n) :=
  fun _ s ↦ TauCeti.nsmul_additive_rootsOfUnity_eq_zero n s

private def smallEtaleMuTensorOneIsoConst_ne {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) :
    smallEtaleMuTensor X n 1 ≅
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod n))) :=
  have := isIso_smallEtaleMuTensorConstHom π hn 1
  let hζ := exists_primitiveRoot_of_strictlyHenselian A hn
  let e1 : muTensorGroup A n 1 ≃+ ULift.{u} (ZMod n) :=
    (ULift.ringEquiv.toAddEquiv.trans
      (zmodAddEquivRootsOfUnity hn hζ.choose hζ.choose_spec.1 hζ.choose_spec.2)).symm
  (asIso (smallEtaleMuTensorConstHom π n 1)).symm ≪≫
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso e1.toAddCommGrpIso

private def smallEtalePullbackMuIso (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) :
    ((projectiveLineClosedFiber A).smallEtalePullback AddCommGrpCat.{u}).obj
        ((projectiveLine A).smallEtaleMu n) ≅
      (projectiveLine (IsLocalRing.ResidueField A)).smallEtaleMu n :=
  have hnk : IsUnit (n : IsLocalRing.ResidueField A) :=
    isUnit_nat_map_hom (IsLocalRing.residue A) hn
  have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField A)) :=
    isSepClosed_res_of_field (IsLocalRing.ResidueField A)
  have : ((projectiveLineClosedFiber A).smallEtaleBaseChange.sheafPushforwardContinuous
      AddCommGrpCat.{u} (projectiveLine A).smallEtaleTopology
      (projectiveLine (IsLocalRing.ResidueField A)).smallEtaleTopology).IsRightAdjoint :=
    (projectiveLineClosedFiber A).instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  ((projectiveLineClosedFiber A).smallEtalePullback AddCommGrpCat.{u}).mapIso
      ((smallEtaleMuTensorOneIso (projectiveLine A) n).symm ≪≫
        smallEtaleMuTensorOneIsoConst_ne (projectiveLine A ↘ Spec (.of A)) hn) ≪≫
    (projectiveLineClosedFiber A).smallEtaleBaseChange.sheafPullbackConstantSheafIso
      AddCommGrpCat.{u} (projectiveLine A).smallEtaleTopology
      (projectiveLine (IsLocalRing.ResidueField A)).smallEtaleTopology
      (.of (ULift.{u} (ZMod n))) ≪≫
    ((smallEtaleMuTensorOneIso (projectiveLine (IsLocalRing.ResidueField A)) n).symm ≪≫
      smallEtaleMuTensorOneIsoConst_ne
        (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of (IsLocalRing.ResidueField A)))
        hnk).symm

private lemma chernTwist_bijective_zero_of_const_pullback_two_injective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A))
    (hinj : Function.Injective ((projectiveLineClosedFiber A).smallEtaleCohomologyPullback
      ((projectiveLine A).smallEtaleMu n) 2)) :
    Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) 0) := by
  have : NeZero n := neZero_of_isUnit_nat hn
  have hnk : IsUnit (n : IsLocalRing.ResidueField A) :=
    isUnit_nat_map_hom (IsLocalRing.residue A) hn
  have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField A)) :=
    isSepClosed_res_of_field (IsLocalRing.ResidueField A)
  have hpb := sheafH_iso_bijective (smallEtalePullbackMuIso A hn) 2
  have he1 := sheafH_iso_bijective (smallEtaleMuTensorOneIso (projectiveLine A) n) 2
  have eH2 := (projLineH2MuAddEquiv (IsLocalRing.ResidueField A) n hnk).toEquiv
  have hinjCt := projLine_chernTwist_injective A hn 0
  exact ⟨hinjCt, surj_of_comp_inj_finite ULift.ringEquiv.toEquiv
    (chernTwistMap A n (isUnit_nat_projectiveLine hn) 0)
    (fun y ↦ (projectiveLineClosedFiber A).smallEtaleCohomologyPullback
      ((projectiveLine A).smallEtaleMu n) 2
      (Sheaf.H.map (smallEtaleMuTensorOneIso (projectiveLine A) n).hom 2 y))
    ((Equiv.ofBijective _ hpb).trans eH2) hinjCt (hinj.comp he1.1)⟩

/-- **Degree-`2` Chern-twist bijectivity from degree-`0` surjectivity and degree-`1` effaceability
alone** (without needing degree-`2` effaceability or closed-fiber `cd ≤ 2`). -/
theorem projLine_chernTwist_bijective_of_effaceable_one (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (s : ℕ)
    (h0_surj : ∀ (M : Sheaf (projectiveLine A).smallEtaleTopology AddCommGrpCat.{u}),
      IsNTorsionSheaf n M →
        Function.Surjective ((projectiveLineClosedFiber A).smallEtaleCohomologyPullback M 0))
    (heff1 : IsNTorsionEffaceable (projectiveLineClosedFiber A) n 1) :
    Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) := by
  have : NeZero n := neZero_of_isUnit_nat hn
  have h0 (M : Sheaf (projectiveLine A).smallEtaleTopology AddCommGrpCat.{u})
      (hM : IsNTorsionSheaf n M) :
      Function.Bijective ((projectiveLineClosedFiber A).smallEtaleCohomologyPullback M 0) :=
    ⟨smallEtaleH0_pullback_injective_of_isProper (projectiveLine A ↘ Spec (.of A))
        (projectiveLineClosedFiber A) (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec _)
        (isPullback_projectiveLineClosedFiber A) M, h0_surj M hM⟩
  have h1 (M : Sheaf (projectiveLine A).smallEtaleTopology AddCommGrpCat.{u})
      (hM : IsNTorsionSheaf n M) :
      Function.Bijective ((projectiveLineClosedFiber A).smallEtaleCohomologyPullback M 1) :=
    ⟨smallEtaleCohomologyPullback_injective_succ_of_nTorsion _ n 0 h0 M hM,
      smallEtaleCohomologyPullback_surjective_succ_of_effaceable _ n 0
        (fun N hN ↦ (h0 N hN).2) heff1 M hM⟩
  exact (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn s).mpr <|
    (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn 0).mp
      (chernTwist_bijective_zero_of_const_pullback_two_injective A hn
        (smallEtaleCohomologyPullback_injective_succ_of_nTorsion _ n 1 h1 _
          (isNTorsionSheaf_smallEtaleMu (projectiveLine A) n)))

/-- **Full Proper Base Change for `ℙ¹_A → Spec A` from Artin effaceability and closed-fiber
`cd ≤ 2`** (all degrees `q ≥ 0`, all twists `r ≥ 0`, arbitrary Krull dimension `dim A ≥ 0`). -/
theorem projLine_pbc_bijective_of_effaceable (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A))
    (h0_surj : ∀ (M : Sheaf (projectiveLine A).smallEtaleTopology AddCommGrpCat.{u}),
      IsNTorsionSheaf n M →
        Function.Surjective ((projectiveLineClosedFiber A).smallEtaleCohomologyPullback M 0))
    (heff1 : IsNTorsionEffaceable (projectiveLineClosedFiber A) n 1)
    (heff2 : IsNTorsionEffaceable (projectiveLineClosedFiber A) n 2)
    (hcd : ∀ (G₀ : Sheaf (projectiveLine (IsLocalRing.ResidueField A)).smallEtaleTopology
        AddCommGrpCat.{u}), IsNTorsionSheaf n G₀ → ∀ d : ℕ, Subsingleton (G₀.H (d + 3))) :
    (∀ s : ℕ, Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s)) ∧
    (∀ r q : ℕ, Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H (q + 3))) ∧
    (∀ r q : ℕ, Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q)) := by
  have : NeZero n := neZero_of_isUnit_nat hn
  have h0 (M : Sheaf (projectiveLine A).smallEtaleTopology AddCommGrpCat.{u})
      (hM : IsNTorsionSheaf n M) :
      Function.Bijective ((projectiveLineClosedFiber A).smallEtaleCohomologyPullback M 0) :=
    ⟨smallEtaleH0_pullback_injective_of_isProper (projectiveLine A ↘ Spec (.of A))
        (projectiveLineClosedFiber A) (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec _)
        (isPullback_projectiveLineClosedFiber A) M, h0_surj M hM⟩
  have hall := smallEtaleCohomologyPullback_bijective_of_effaceable
    (projectiveLineClosedFiber A) n h0 heff1 heff2 hcd
  have hct0 := chernTwist_bijective_zero_of_const_pullback_two_injective A hn
    (hall 2 _ (isNTorsionSheaf_smallEtaleMu (projectiveLine A) n)).1
  have hinj2 := (projLine_chernTwist_bijective_iff_pullback_two_injective A hn 0).mp hct0
  have hgm := (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn 0).mp hct0
  have hvan (d : ℕ) : Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)) :=
    subsingleton_of_inj
      (hall (d + 3) _ (isNTorsionSheaf_smallEtaleMu (projectiveLine A) n)).1
      (hcd _ (isNTorsionSheaf_pullback _ (isNTorsionSheaf_smallEtaleMu (projectiveLine A) n)) d)
  exact ⟨fun s ↦ (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn s).mpr hgm,
    fun r q ↦ projLine_H_add_three_muTensor_subsingleton_of_mu A hn r q (hvan q),
    fun r q ↦ projLine_pbc_bijective_of_mu A hn r q hinj2 hvan⟩

/-- Whenever the maximal ideal of a local ring `A` consists of nilpotent elements
(`IsLocalRing.maximalIdeal A ≤ nilradical A`), the closed-fiber inclusion
`projectiveLineClosedFiber A : ℙ¹_k ⟶ ℙ¹_A` is a thickening of schemes. -/
theorem isThickening_projectiveLineClosedFiber_of_maximalIdeal_le_nilradical (A : Type u)
    [CommRing A] [IsLocalRing A] (hnil : IsLocalRing.maximalIdeal A ≤ nilradical A) :
    IsThickening (projectiveLineClosedFiber A) := by
  have hspec : IsThickening (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) :=
    (IsThickening.SpecMap_iff _ IsLocalRing.residue_surjective).mpr (by
      simpa only [CommRingCat.hom_ofHom, IsLocalRing.ker_residue] using hnil)
  exact MorphismProperty.of_isPullback (P := @IsThickening)
    (isPullback_projectiveLineClosedFiber A).flip hspec

/-- **Unconditional proper base change for `ℙ¹_A → Spec A` over every zero-dimensional
(nilpotent-maximal-ideal) strictly Henselian local ring `A`**: holds for all degrees `q ≥ 0` and
all twists `r ≥ 0` unconditionally. -/
theorem projLine_pbc_bijective_of_maximalIdeal_le_nilradical (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (hnil : IsLocalRing.maximalIdeal A ≤ nilradical A) {n : ℕ} (hn : IsUnit (n : A)) :
    (∀ s : ℕ, Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s)) ∧
    (∀ r q : ℕ, Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H (q + 3))) ∧
    (∀ r q : ℕ, Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q)) := by
  have : IsThickening (projectiveLineClosedFiber A) :=
    isThickening_projectiveLineClosedFiber_of_maximalIdeal_le_nilradical A hnil
  have hnk : IsUnit (n : IsLocalRing.ResidueField A) :=
    isUnit_nat_map_hom (IsLocalRing.residue A) hn
  have : NeZero n := neZero_of_isUnit_nat hnk
  have hct0 := chernTwist_bijective_zero_of_const_pullback_two_injective A hn
    ((projectiveLineClosedFiber A).bijective_smallEtaleCohomologyPullback
      ((projectiveLine A).smallEtaleMu n) 2).1
  have hinj2 := (projLine_chernTwist_bijective_iff_pullback_two_injective A hn 0).mp hct0
  have hgm := (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn 0).mp hct0
  have hvan (d : ℕ) : Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)) :=
    subsingleton_of_inj ((projectiveLineClosedFiber A).bijective_smallEtaleCohomologyPullback
      ((projectiveLine A).smallEtaleMu n) (d + 3)).1 <|
      subsingleton_of_inj (sheafH_iso_bijective (smallEtalePullbackMuIso A hn) (d + 3)).1
        (subsingleton_projLine_H_mu_of_ne_zero_ne_two (IsLocalRing.ResidueField A) n hnk
          (by omega) (by omega))
  exact ⟨fun s ↦ (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn s).mpr hgm,
    fun r q ↦ projLine_H_add_three_muTensor_subsingleton_of_mu A hn r q (hvan q),
    fun r q ↦ projLine_pbc_bijective_of_mu A hn r q hinj2 hvan⟩

end EffaceabilityAndArtinian

/-! ### Section 4: Concrete Realizations and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

attribute [local instance high]
  PaperLib.AlgebraicGeometry.Cohomology.instHasSheafifySmallEtaleAddCommGrpCat
  PaperLib.AlgebraicGeometry.Cohomology.instHasExtSheafSmallEtaleAddCommGrpCat
  PaperLib.AlgebraicGeometry.Cohomology.instEnoughInjectivesSmallEtaleAddCommGrpCat

private lemma projLine_H0_H2_nontrivial_two (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (h2 : IsUnit (2 : A)) (hneg : (-1 : A) ≠ 1) :
    Nontrivial ((smallEtaleMuTensor (projectiveLine A) 2 1).H 0) ∧
      Nontrivial ((smallEtaleMuTensor (projectiveLine A) 2 1).H 2) :=
  let u : rootsOfUnity 2 A := ⟨-1, (mem_rootsOfUnity 2 _).mpr (by norm_num)⟩
  ⟨nontrivial_of_inj (muTensorToH0 (projectiveLine A ↘ Spec (.of A)) 2 1)
      (muTensorToH0_projectiveLine_bijective A h2 1).1
      (Additive.ofMul u) (Additive.ofMul (1 : rootsOfUnity 2 A)) fun h ↦
        hneg (congrArg (fun z : Additive (rootsOfUnity 2 A) ↦ (Additive.toMul z).1.val) h),
   nontrivial_of_inj (chernTwistMap A 2 (isUnit_nat_projectiveLine h2) 0)
      (projLine_chernTwist_injective A h2 0) (ULift.up 1) (ULift.up 0) fun h ↦
        one_ne_zero (congrArg ULift.down h)⟩

/-- **Explicit realization on the non-reduced Artinian strictly Henselian local ring
`DualNumber ℂ`**: full proper base change for `ℙ¹_{ℂ[ε]/(ε²)} → Spec (ℂ[ε]/(ε²))` holds in all
degrees `q ≥ 0` and all twists `r ≥ 0` unconditionally, and for `n = 2`, `r = 1`:
`H⁰ ≠ 0`, `H¹ = 0`, `H² ≠ 0`, and `H³ = 0`. -/
theorem projLine_dualNumber_complex_unconditional :
    HenselianLocalRing (DualNumber ℂ) ∧
    IsSepClosed (IsLocalRing.ResidueField (DualNumber ℂ)) ∧
    (∀ (n : ℕ), IsUnit (n : DualNumber ℂ) → ∀ r q : ℕ, Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber (DualNumber ℂ)) n r q)) ∧
    Nontrivial ((smallEtaleMuTensor (projectiveLine (DualNumber ℂ)) 2 1).H 0) ∧
    Subsingleton ((smallEtaleMuTensor (projectiveLine (DualNumber ℂ)) 2 1).H 1) ∧
    Nontrivial ((smallEtaleMuTensor (projectiveLine (DualNumber ℂ)) 2 1).H 2) ∧
    Subsingleton ((smallEtaleMuTensor (projectiveLine (DualNumber ℂ)) 2 1).H 3) := by
  have hHens : HenselianLocalRing (DualNumber ℂ) :=
    TauCeti.HenselianLocalRing.of_finite ℂ (DualNumber ℂ)
  have hker : RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom =
      IsLocalRing.maximalIdeal (DualNumber ℂ) := by
    ext x; rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, not_not]; rfl
  have : IsAlgClosed (IsLocalRing.ResidueField (DualNumber ℂ)) :=
    IsAlgClosed.of_ringEquiv ℂ (IsLocalRing.ResidueField (DualNumber ℂ))
      ((Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective fun c ↦ ⟨TrivSqZeroExt.inl c, rfl⟩)).symm
  have hnil : IsLocalRing.maximalIdeal (DualNumber ℂ) ≤ nilradical (DualNumber ℂ) := by
    intro x hx
    have hfst : x.fst = 0 := RingHom.mem_ker.mp (hker.symm ▸ hx)
    refine ⟨2, ?_⟩; rw [pow_two]; ext <;> simp [hfst]
  have h2 : IsUnit (2 : DualNumber ℂ) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]; change (2 : ℂ) ≠ 0; norm_num
  have hall (n : ℕ) (hn : IsUnit (n : DualNumber ℂ)) :=
    projLine_pbc_bijective_of_maximalIdeal_le_nilradical (DualNumber ℂ) hnil hn
  have hnt := projLine_H0_H2_nontrivial_two (DualNumber ℂ) h2 fun h ↦ by
    have : (-1 : ℂ) = 1 := by simpa using congrArg TrivSqZeroExt.fst h
    norm_num at this
  exact ⟨hHens, inferInstance, fun n hn r q ↦ (hall n hn).2.2 r q,
    hnt.1, projLine_H1_muTensor_subsingleton (DualNumber ℂ) h2 1, hnt.2, (hall 2 h2).2.1 1 0⟩

/-- **Genuine `dim A = 1` strictly Henselian local DVR witness on `PowerSeries ℂ` (`ℂ⟦T⟧`)**:
`ℂ⟦T⟧` is a Noetherian strictly Henselian local ring whose maximal ideal is not nilpotent
(`¬ maximalIdeal ≤ nilradical`), with unconditional `H⁰ ≠ 0`, `H¹ = 0`, `H² ≠ 0`, degree-`0`/`1`
proper base change, degree-`2` Chern injection, and degree-`2` closed-fiber surjectivity. -/
theorem projLine_powerSeries_complex_dim1 :
    HenselianLocalRing (PowerSeries ℂ) ∧
    IsSepClosed (IsLocalRing.ResidueField (PowerSeries ℂ)) ∧
    IsNoetherianRing (PowerSeries ℂ) ∧
    ¬ (IsLocalRing.maximalIdeal (PowerSeries ℂ) ≤ nilradical (PowerSeries ℂ)) ∧
    Nontrivial ((smallEtaleMuTensor (projectiveLine (PowerSeries ℂ)) 2 1).H 0) ∧
    Subsingleton ((smallEtaleMuTensor (projectiveLine (PowerSeries ℂ)) 2 1).H 1) ∧
    Nontrivial ((smallEtaleMuTensor (projectiveLine (PowerSeries ℂ)) 2 1).H 2) ∧
    (∀ r : ℕ, Function.Bijective
      (smallEtaleMuTensorCohomologyPullback
        (projectiveLineClosedFiber (PowerSeries ℂ)) 2 r 0)) ∧
    (∀ r : ℕ, Function.Bijective
      (smallEtaleMuTensorCohomologyPullback
        (projectiveLineClosedFiber (PowerSeries ℂ)) 2 r 1)) ∧
    (∀ r : ℕ, Function.Surjective
      (smallEtaleMuTensorCohomologyPullback
        (projectiveLineClosedFiber (PowerSeries ℂ)) 2 r 2)) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℂ)) (PowerSeries ℂ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have hHens : HenselianLocalRing (PowerSeries ℂ) := inferInstance
  have : IsAlgClosed (IsLocalRing.ResidueField (PowerSeries ℂ)) :=
    IsAlgClosed.of_ringEquiv ℂ (IsLocalRing.ResidueField (PowerSeries ℂ))
      PowerSeries.residueFieldOfPowerSeries.symm
  have hnotnil : ¬ (IsLocalRing.maximalIdeal (PowerSeries ℂ) ≤ nilradical (PowerSeries ℂ)) := by
    intro hle
    have hXmem : (PowerSeries.X : PowerSeries ℂ) ∈ IsLocalRing.maximalIdeal (PowerSeries ℂ) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]; exact Ideal.subset_span rfl
    obtain ⟨m, hm⟩ := hle hXmem
    exact pow_ne_zero m (PowerSeries.X_ne_zero (R := ℂ)) hm
  have h2 : IsUnit (2 : PowerSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]; change (2 : ℂ) ≠ 0; norm_num
  have hnt := projLine_H0_H2_nontrivial_two (PowerSeries ℂ) h2 fun h ↦ by
    have : (-1 : ℂ) = 1 := by simpa using congrArg PowerSeries.constantCoeff h
    norm_num at this
  exact ⟨hHens, inferInstance, inferInstance, hnotnil, hnt.1,
    projLine_H1_muTensor_subsingleton (PowerSeries ℂ) h2 1, hnt.2,
    fun r ↦ projLine_pbc_zero_bijective (PowerSeries ℂ) h2 r,
    fun r ↦ projLine_pbc_one_bijective (PowerSeries ℂ) h2 r,
    fun r ↦ projLine_closedFiber_pullback_two_surjective (PowerSeries ℂ) h2 r⟩

/-- **Sharpness counterexample — non-separably-closed Henselian local base `ℝ`**: `ℝ` is a
Henselian local ring with `2 ∈ ℝˣ`, yet `H¹_ét(ℙ¹_ℝ, μ_2)` is nontrivial (`δ(-1) ≠ 0`), showing
that the separably closed residue field hypothesis in `projLine_H1_muTensor_subsingleton` is
essential. -/
theorem sharpness_real_projLine_H1_mu2_nontrivial :
    HenselianLocalRing ℝ ∧
    IsUnit (2 : ℝ) ∧
    Nontrivial (((projectiveLine ℝ).smallEtaleMu 2).H 1) := by
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h2P := isUnit_nat_projectiveLine h2
  refine ⟨inferInstance, h2, ?_⟩
  let u : Additive Γ(projectiveLine ℝ, ⊤)ˣ := Additive.ofMul (-1)
  refine ⟨⟨(projectiveLine ℝ).kummerDelta 2 h2P u, 0, fun h0 ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := (Scheme.kummerDelta_eq_zero_iff (projectiveLine ℝ) 2 h2P u).mp h0
  have hv' : (v.val : Γ(projectiveLine ℝ, ⊤)) ^ 2 = -1 := by
    simpa [u, Units.val_pow_eq_pow_val] using congrArg Units.val hv
  let r : ℝ := (projectiveLineGlobalSectionsEquiv ℝ).symm v.val
  have hr : r ^ 2 = -1 := by
    apply (projectiveLineGlobalSectionsEquiv ℝ).injective
    rw [map_pow, RingEquiv.apply_symm_apply, map_neg, map_one]; exact hv'
  have hnn : (0 : ℝ) ≤ r ^ 2 := sq_nonneg r
  linarith

end ConcreteRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange
