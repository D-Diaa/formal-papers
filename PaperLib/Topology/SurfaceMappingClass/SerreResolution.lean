module

public import PaperLib.Topology.SurfaceMappingClass.CyclicExtRigidity
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import PaperLib.Algebra.Homology.BoundedProjRes
import PaperLib.Algebra.Homology.TrivialModule
import PaperLib.GroupTheory.Cohomology.SerreTensor
import PaperLib.GroupTheory.Growth.CompleteSeries
import PaperLib.Topology.SurfaceMappingClass.SwanTrace
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Serre's Finite Projective Resolution and Euler Characteristic Vanishing

Proves `euler_char_eq_zero_of_torsionFree_cyclicExt` by combining Serre's bounded projective
resolution (`exists_bounded_proj_res`), restriction/coinvariant Swan trace vanishing, Schanuel's
lemma, and the Hopf trace formula.

## Main declarations

* `TauCeti.SurfaceGroup.Orientable.euler_char_eq_zero_of_torsionFree_cyclicExt`: if a prime-index
  cyclic extension `E` of a group `G` admitting a two-term free resolution is torsion-free and `θ`
  acts trivially on `G`-coinvariants of the resolution, then the alternating trace of the induced
  endomorphism vanishes (`1 - r₁ + r₂ = 0`).
-/

namespace TauCeti.SurfaceGroup.Orientable

open scoped TensorProduct
open LinearMap (comp_apply comp_assoc id_comp comp_id range ker mem_range mem_ker mem_range_self)
open PaperLib.Algebra.Homology

private abbrev MA (H : Type) := MonoidAlgebra ℤ H

private noncomputable abbrev aug (H : Type) [Monoid H] := MonoidAlgebra.augmentation ℤ H

private theorem aug_eq_augHom (H : Type) [Monoid H] (r : MA H) :
    aug H r = PaperLib.MonoidAlgebra.augmentationHom ℤ H r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single g a =>
    rw [MonoidAlgebra.augmentation_single, PaperLib.MonoidAlgebra.augmentationHom_single]

section ResGCoinv

private structure ExtCtx : Type 1 where
  G : Type
  [instG : Group G]
  θ : MulAut G
  z : G
  p : ℕ
  hp : p.Prime
  hθz : θ z = z
  hθp : θ ^ p = MulAut.conj z

instance instGroupExtCtx (c : ExtCtx) : Group c.G := c.instG

private abbrev ExtCtx.E (c : ExtCtx) : Type := CyclicExt c.θ c.z c.p c.hp.pos c.hθz c.hθp

private abbrev ExtCtx.RE (c : ExtCtx) : Type := MA c.E

private abbrev ExtCtx.gen (c : ExtCtx) : c.E := CyclicExt.gen c.hp.one_lt

private noncomputable abbrev ExtCtx.inlRH (c : ExtCtx) : MA c.G →+* c.RE :=
  MonoidAlgebra.mapDomainRingHom ℤ
    (CyclicExt.inl (hn := c.hp.pos) (hθz := c.hθz) (hθn := c.hθp))

private noncomputable abbrev θRH {G : Type} [Group G] (θ : MulAut G) : MA G →+* MA G :=
  MonoidAlgebra.mapDomainRingHom ℤ θ.toMonoidHom

private noncomputable abbrev ExtCtx.projRH (c : ExtCtx) :
    c.RE →+* MA (Multiplicative (ZMod c.p)) :=
  MonoidAlgebra.mapDomainRingHom ℤ
    (CyclicExt.toZMod (hn := c.hp.pos) (hθz := c.hθz) (hθn := c.hθp))

theorem aug_mapDomainRH {H₁ H₂ : Type} [Monoid H₁] [Monoid H₂]
    (f : H₁ →* H₂) (r : MA H₁) : aug H₂ (MonoidAlgebra.mapDomainRingHom ℤ f r) = aug H₁ r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single g a =>
      change aug H₂ (MonoidAlgebra.mapDomain f (MonoidAlgebra.single g a)) = _
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.augmentation_single,
        MonoidAlgebra.augmentation_single]

@[ext]
private structure ResG (c : ExtCtx) (M : Type) : Type where
  val : M

variable {c : ExtCtx}

instance instAddCommGroupResG {M : Type} [AddCommGroup M] : AddCommGroup (ResG c M) where
  zero := ⟨0⟩; add a b := ⟨a.1 + b.1⟩; neg a := ⟨-a.1⟩; sub a b := ⟨a.1 - b.1⟩
  nsmul n a := ⟨n • a.1⟩; zsmul n a := ⟨n • a.1⟩
  add_assoc _ _ _ := ResG.ext (add_assoc _ _ _); zero_add _ := ResG.ext (zero_add _)
  add_zero _ := ResG.ext (add_zero _); add_comm _ _ := ResG.ext (add_comm _ _)
  neg_add_cancel _ := ResG.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ResG.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ResG.ext (zero_nsmul _); nsmul_succ _ _ := ResG.ext (succ_nsmul _ _)
  zsmul_zero' _ := ResG.ext (zero_zsmul _)
  zsmul_succ' _ _ := ResG.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ResG.ext (SubNegMonoid.zsmul_neg' _ _)

noncomputable instance instModuleResG {M : Type} [AddCommGroup M] [Module c.RE M] :
    Module (MA c.G) (ResG c M) where
  smul r x := ⟨c.inlRH r • x.val⟩
  one_smul x := ResG.ext <| by change c.inlRH 1 • x.val = _; rw [map_one, one_smul]
  mul_smul r s x := ResG.ext <| by
    change c.inlRH (r * s) • x.val = c.inlRH r • (c.inlRH s • x.val); rw [map_mul, mul_smul]
  smul_zero _ := ResG.ext (smul_zero _); smul_add _ _ _ := ResG.ext (smul_add _ _ _)
  add_smul r s x := ResG.ext <| by
    change c.inlRH (r + s) • x.val = _ + _; rw [map_add, add_smul]; rfl
  zero_smul x := ResG.ext <| by change c.inlRH 0 • x.val = 0; rw [map_zero, zero_smul]

private def resGMap {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module c.RE M] [Module c.RE N]
    (f : M →ₗ[c.RE] N) : ResG c M →ₗ[MA c.G] ResG c N where
  toFun x := ⟨f x.val⟩; map_add' _ _ := ResG.ext (map_add f _ _)
  map_smul' r x := ResG.ext (map_smul f (c.inlRH r) x.val)

theorem resGMap_range_eq_ker {K M N : Type} [AddCommGroup K] [AddCommGroup M] [AddCommGroup N]
    [Module c.RE K] [Module c.RE M] [Module c.RE N] {i : K →ₗ[c.RE] M} {π : M →ₗ[c.RE] N}
    (hex : range i = ker π) : range (resGMap (c := c) i) = ker (resGMap (c := c) π) := by
  ext x
  exact ⟨fun ⟨k, hk⟩ ↦ ResG.ext (mem_ker.mp (hex ▸ ⟨k.val, congrArg ResG.val hk⟩)),
    fun hx ↦ let ⟨k, hk⟩ := hex.symm ▸ mem_ker.mpr (congrArg ResG.val (mem_ker.mp hx))
      ⟨⟨k⟩, ResG.ext hk⟩⟩

theorem inl_mul_gen_pow_single (g : c.G) (a : ℤ) (k : Fin c.p) :
    c.inlRH (MonoidAlgebra.single g a) * MonoidAlgebra.of ℤ c.E (c.gen ^ k.val) =
      MonoidAlgebra.single (⟨g, k⟩ : c.E) a := by
  change MonoidAlgebra.mapDomain CyclicExt.inl (MonoidAlgebra.single g a) *
    MonoidAlgebra.single _ 1 = _
  rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, mul_one,
    CyclicExt.inl_mul_gen_pow c.hp.one_lt g k]

private noncomputable def resGReEquiv : ResG c c.RE ≃ₗ[MA c.G] (Fin c.p → MA c.G) := by
  classical
  let ψ : (Fin c.p → MA c.G) →ₗ[MA c.G] ResG c c.RE :=
    { toFun := fun v ↦ ⟨∑ k : Fin c.p, c.inlRH (v k) * MonoidAlgebra.of ℤ c.E (c.gen ^ k.val)⟩
      map_add' := fun u v ↦ ResG.ext <| by
        change ∑ k : Fin c.p, c.inlRH (u k + v k) * _ =
          (∑ k : Fin c.p, c.inlRH (u k) * _) + ∑ k : Fin c.p, c.inlRH (v k) * _
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ ResG.ext <| by
        change ∑ k : Fin c.p, c.inlRH (r * v k) * _ = c.inlRH r * ∑ k : Fin c.p, _
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc] }
  let φ : c.RE →ₗ[ℤ] (Fin c.p → MA c.G) :=
    (Finsupp.linearCombination ℤ fun e : c.E ↦
      Pi.single (M := fun _ : Fin c.p ↦ MA c.G) e.snd (MonoidAlgebra.of ℤ c.G e.fst)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hφs (e : c.E) (a : ℤ) :
      φ (MonoidAlgebra.single e a) = Pi.single e.snd (MonoidAlgebra.single e.fst a) := by
    change Finsupp.linearCombination ℤ _ (Finsupp.single e a) = _
    rw [Finsupp.linearCombination_single]; funext j; by_cases hj : j = e.snd
    · subst hj; rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, MonoidAlgebra.smul_of]
    · simp [Pi.single_eq_of_ne hj]
  have hleft : Function.LeftInverse (fun x ↦ φ x.val) ψ := fun v ↦ by
    change φ (∑ k : Fin c.p, c.inlRH (v k) * MonoidAlgebra.of ℤ c.E (c.gen ^ k.val)) = v
    rw [map_sum]
    have hterm (k : Fin c.p) :
        φ (c.inlRH (v k) * MonoidAlgebra.of ℤ c.E (c.gen ^ k.val)) = Pi.single k (v k) := by
      generalize v k = r
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ => rw [map_add, add_mul, map_add, h₁, h₂, Pi.single_add]
      | single g a => rw [inl_mul_gen_pow_single, hφs]
    simp_rw [hterm]; funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hright : Function.RightInverse (fun x ↦ φ x.val) ψ := fun ⟨r⟩ ↦ by
    induction r using MonoidAlgebra.induction_linear with
    | zero => change ψ (φ 0) = 0; simp
    | add _ _ h₁ h₂ => change ψ (φ (_ + _)) = ⟨_⟩ + ⟨_⟩; rw [map_add, map_add, h₁, h₂]
    | single e a =>
        apply ResG.ext; dsimp only; rw [hφs]
        change ∑ k : Fin c.p, c.inlRH ((Pi.single e.snd (MonoidAlgebra.single e.fst a) :
            Fin c.p → MA c.G) k) * MonoidAlgebra.of ℤ c.E (c.gen ^ k.val) = _
        rw [Finset.sum_eq_single e.snd (fun _ _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp),
          Pi.single_eq_same, inl_mul_gen_pow_single]
  exact (LinearEquiv.ofBijective ψ ⟨hleft.injective, hright.surjective⟩).symm

private def resGPiEquiv (m : ℕ) (M : Type) [AddCommGroup M] [Module c.RE M] :
    ResG c (Fin m → M) ≃ₗ[MA c.G] (Fin m → ResG c M) where
  toFun x i := ⟨x.val i⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v := ⟨fun i ↦ (v i).val⟩; left_inv _ := rfl; right_inv _ := rfl

private noncomputable def resGFinReEquiv (m : ℕ) :
    ResG c (Fin m → c.RE) ≃ₗ[MA c.G] (Fin m → Fin c.p → MA c.G) :=
  (resGPiEquiv m _).trans (LinearEquiv.piCongrRight fun _ ↦ resGReEquiv)

theorem resG_projective_of_projective_finite {M : Type} [AddCommGroup M] [Module c.RE M]
    [Module.Projective c.RE M] [Module.Finite c.RE M] :
    Module.Projective (MA c.G) (ResG c M) := by
  obtain ⟨N, s, hs⟩ := Module.Finite.exists_fin' c.RE M
  obtain ⟨i, hsi⟩ := s.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have : Module.Projective (MA c.G) (ResG c (Fin N → c.RE)) :=
    Module.Projective.of_equiv' (resGFinReEquiv N).symm
  exact Module.Projective.of_split (resGMap i) (resGMap s)
    (by ext x; exact congrArg (fun f : M →ₗ[_] M ↦ f x.val) hsi)

theorem finite_of_resG_finite {M : Type} [AddCommGroup M] [Module c.RE M]
    [Module.Finite (MA c.G) (ResG c M)] : Module.Finite c.RE M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (MA c.G) (ResG c M)
  let g : (Fin n → c.RE) →ₗ[c.RE] M :=
    { toFun := fun v ↦ ∑ i : Fin n, v i • (f (Pi.single i 1)).val
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective g fun m ↦ ?_
  obtain ⟨u, hu⟩ := hf ⟨m⟩
  refine ⟨fun i ↦ c.inlRH (u i), ?_⟩
  have hval (h : Fin n → ResG c M) : (∑ i : Fin n, h i).val = ∑ i : Fin n, (h i).val :=
    map_sum ({ toFun := ResG.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      ResG c M →+ M) h Finset.univ
  have hu_sum : u = ∑ i : Fin n, u i • Pi.single i (1 : MA c.G) :=
    funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply]
  calc g (fun i ↦ c.inlRH (u i))
      = (∑ i : Fin n, u i • f (Pi.single i 1)).val := (hval _).symm
    _ = (f (∑ i : Fin n, u i • Pi.single i 1)).val := by simp [map_sum, map_smul]
    _ = m := by rw [← hu_sum]; exact congrArg ResG.val hu

private noncomputable def resGTrivModEquiv : ResG c (TrivMod ℤ c.E) ≃ₗ[MA c.G] TrivMod ℤ c.G where
  toFun x := TrivMod.of x.val.val
  map_add' _ _ := rfl
  map_smul' r x := TrivMod.ext <| by
    change (c.inlRH r • x.val).val =
      (r • TrivMod.of (G := c.G) x.val.val).val
    rw [TrivMod.smul_val, TrivMod.smul_val, TrivMod.of_val, ← aug_eq_augHom, ← aug_eq_augHom,
      aug_mapDomainRH]
  invFun y := ⟨TrivMod.of y.val⟩
  left_inv _ := rfl; right_inv _ := rfl

private noncomputable def resGActGen (M : Type) [AddCommGroup M] [Module c.RE M] :
    ResG c M →ₛₗ[θRH c.θ] ResG c M where
  toFun x := ⟨MonoidAlgebra.of ℤ c.E c.gen • x.val⟩
  map_add' _ _ := ResG.ext (smul_add _ _ _)
  map_smul' r x := ResG.ext <| by
    have hcomm (r : MA c.G) :
        MonoidAlgebra.of ℤ c.E c.gen * c.inlRH r =
          c.inlRH (θRH c.θ r) * MonoidAlgebra.of ℤ c.E c.gen := by
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
      | single g a =>
          change MonoidAlgebra.single _ 1 *
              MonoidAlgebra.mapDomain CyclicExt.inl (MonoidAlgebra.single g a) =
            MonoidAlgebra.mapDomain CyclicExt.inl
              (MonoidAlgebra.mapDomain c.θ.toMonoidHom (MonoidAlgebra.single g a)) *
              MonoidAlgebra.single _ 1
          rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
            MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one,
            CyclicExt.gen_mul_inl c.hp.one_lt g]; rfl
    change MonoidAlgebra.of ℤ c.E c.gen • (c.inlRH r • x.val) = _
    rw [← mul_smul, hcomm, mul_smul]; rfl

variable {G : Type} [Group G]

private def augSub (H : Type) [Group H] (M : Type) [AddCommGroup M] [Module (MA H) M] :
    Submodule ℤ M :=
  Submodule.span ℤ { y | ∃ (g : H) (m : M), y = (MonoidAlgebra.of ℤ H g - 1) • m }

private abbrev Coinv (H : Type) [Group H] (M : Type) [AddCommGroup M] [Module (MA H) M] : Type :=
  M ⧸ augSub H M

private abbrev IsGroupMap (σ : MA G →+* MA G) : Prop :=
  ∀ g : G, ∃ g' : G, σ (MonoidAlgebra.of ℤ G g) = MonoidAlgebra.of ℤ G g'

theorem isGroupMap_comp {σ₁ σ₂ σ₃ : MA G →+* MA G} [RingHomCompTriple σ₁ σ₂ σ₃]
    (h₁ : IsGroupMap σ₁) (h₂ : IsGroupMap σ₂) : IsGroupMap σ₃ :=
  fun g ↦ let ⟨g₁, hg₁⟩ := h₁ g; let ⟨g₂, hg₂⟩ := h₂ g₁
  ⟨g₂, by rw [← RingHomCompTriple.comp_apply (σ₁₂ := σ₁) (σ₂₃ := σ₂), hg₁, hg₂]⟩

private noncomputable def coinvMap {σ : MA G →+* MA G} (hσ : IsGroupMap σ)
    {M N : Type} [AddCommGroup M] [Module (MA G) M] [AddCommGroup N] [Module (MA G) N]
    (f : M →ₛₗ[σ] N) : Coinv G M →ₗ[ℤ] Coinv G N :=
  Submodule.mapQ (augSub G M) (augSub G N)
    { toFun := f, map_add' := f.map_add, map_smul' := fun _ _ ↦ by simp }
    (by
      rw [augSub, Submodule.span_le]; rintro _ ⟨g, m, rfl⟩; rcases hσ g with ⟨g', hg'⟩
      change f ((MonoidAlgebra.of ℤ G g - 1) • m) ∈ augSub G N
      rw [map_smulₛₗ, map_sub, map_one, hg']; exact Submodule.subset_span ⟨g', f m, rfl⟩)

theorem hσ_id : IsGroupMap (RingHom.id (MA G)) := fun g ↦ ⟨g, rfl⟩

theorem hσ_θ (θ : MulAut G) : IsGroupMap (θRH θ) := fun g ↦
  ⟨θ g, by
    change MonoidAlgebra.mapDomain θ.toMonoidHom (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single (θ g) 1
    rw [MonoidAlgebra.mapDomain_single]; rfl⟩

theorem coinvMap_comp {σ₁ σ₂ σ₃ : MA G →+* MA G} [RingHomCompTriple σ₁ σ₂ σ₃]
    (hσ₁ : IsGroupMap σ₁) (hσ₂ : IsGroupMap σ₂) (hσ₃ : IsGroupMap σ₃)
    {M N P : Type} [AddCommGroup M] [Module (MA G) M] [AddCommGroup N] [Module (MA G) N]
    [AddCommGroup P] [Module (MA G) P] (g : N →ₛₗ[σ₂] P) (f : M →ₛₗ[σ₁] N) :
    coinvMap hσ₃ (g.comp f) = (coinvMap hσ₂ g).comp (coinvMap hσ₁ f) :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl

private noncomputable def liftQ {σ : MA G →+* MA G} (hσ : IsGroupMap σ)
    {M N : Type} [AddCommGroup M] [Module (MA G) M] [AddCommGroup N] [Module (MA G) N]
    (u : M →ₛₗ[σ] N) : (ℚ ⊗[ℤ] Coinv G M) →ₗ[ℚ] (ℚ ⊗[ℤ] Coinv G N) :=
  (coinvMap hσ u).baseChange ℚ

theorem liftQ_comp {σ₁ σ₂ σ₃ : MA G →+* MA G} [RingHomCompTriple σ₁ σ₂ σ₃]
    {h₁ : IsGroupMap σ₁} {h₂ : IsGroupMap σ₂}
    {M N P : Type} [AddCommGroup M] [Module (MA G) M] [AddCommGroup N] [Module (MA G) N]
    [AddCommGroup P] [Module (MA G) P] (u : N →ₛₗ[σ₂] P) (v : M →ₛₗ[σ₁] N) :
    (liftQ h₂ u).comp (liftQ h₁ v) = liftQ (isGroupMap_comp h₁ h₂) (u.comp v) := by
  dsimp only [liftQ]; rw [← LinearMap.baseChange_comp, ← coinvMap_comp h₁ h₂]

theorem liftQ_add {σ : MA G →+* MA G} {hσ : IsGroupMap σ}
    {M N : Type} [AddCommGroup M] [Module (MA G) M] [AddCommGroup N] [Module (MA G) N]
    (u v : M →ₛₗ[σ] N) : liftQ hσ u + liftQ hσ v = liftQ hσ (u + v) := by
  dsimp only [liftQ]; rw [← LinearMap.baseChange_add]
  exact congrArg (LinearMap.baseChange ℚ)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)

theorem liftQ_sub {σ : MA G →+* MA G} {hσ : IsGroupMap σ}
    {M N : Type} [AddCommGroup M] [Module (MA G) M] [AddCommGroup N] [Module (MA G) N]
    (u v : M →ₛₗ[σ] N) : liftQ hσ u - liftQ hσ v = liftQ hσ (u - v) := by
  dsimp only [liftQ]; rw [← LinearMap.baseChange_sub]
  exact congrArg (LinearMap.baseChange ℚ)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)

theorem liftQ_zero {σ : MA G →+* MA G} (hσ : IsGroupMap σ)
    {M N : Type} [AddCommGroup M] [Module (MA G) M] [AddCommGroup N] [Module (MA G) N] :
    liftQ hσ (0 : M →ₛₗ[σ] N) = 0 := by
  dsimp only [liftQ]
  rw [show coinvMap hσ (0 : M →ₛₗ[σ] N) = 0 from
    LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl,
    LinearMap.baseChange_zero]

theorem liftQ_id {M : Type} [AddCommGroup M] [Module (MA G) M] :
    liftQ (G := G) hσ_id (LinearMap.id : M →ₗ[MA G] M) = .id := by
  dsimp only [liftQ]
  rw [show coinvMap (G := G) hσ_id (LinearMap.id : M →ₗ[MA G] M) = .id from
    LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl, LinearMap.baseChange_id]

private noncomputable def coinvPiEquiv (k : ℕ) (M : Type) [AddCommGroup M] [Module (MA G) M] :
    Coinv G (Fin k → M) ≃ₗ[ℤ] (Fin k → Coinv G M) :=
  let fwd := LinearMap.pi fun i ↦
    coinvMap hσ_id (LinearMap.proj (R := MA G) (φ := fun _ : Fin k ↦ M) i)
  let bwd := ∑ i : Fin k, (coinvMap (G := G) hσ_id
    (LinearMap.single (MA G) (fun _ : Fin k ↦ M) i)).comp (LinearMap.proj i)
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun v ↦ funext fun j ↦ by
      simp only [comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.pi_apply,
        LinearMap.sum_apply, map_sum, LinearMap.proj_apply]
      rw [Finset.sum_eq_single j]
      · obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (v j); rw [← hm]
        change Submodule.Quotient.mk (Pi.single (M := fun _ : Fin k ↦ M) j m j) = _; simp
      · intro i _ hij; obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (v i); rw [← hm]
        change Submodule.Quotient.mk (Pi.single (M := fun _ : Fin k ↦ M) i m j) = 0
        simp [hij.symm]
      · simp)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
      simp only [comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.sum_apply,
        LinearMap.proj_apply, LinearMap.pi_apply]
      change ∑ i : Fin k, (augSub G (Fin k → M)).mkQ (Pi.single i (v i)) = (augSub G _).mkQ v
      rw [← map_sum]; congr 1; funext j; simp [Finset.sum_apply, Pi.single_apply])

private noncomputable def coinvRGEquiv : Coinv G (MA G) ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (augSub G _)
      { toFun := aug G, map_add' := map_add _, map_smul' := fun _ _ ↦ by simp }
      (by
        rw [augSub, Submodule.span_le]; rintro _ ⟨g, r, rfl⟩
        change aug G ((MonoidAlgebra.of ℤ G g - 1) * r) = 0; simp [MonoidAlgebra.of_apply]))
    { toFun := fun k ↦ Submodule.Quotient.mk (k • (1 : MA G))
      map_add' := fun _ _ ↦ by rw [add_smul]; rfl
      map_smul' := fun _ _ ↦ by
        change Submodule.Quotient.mk ((_ * _) • (1 : MA G)) = _; rw [mul_smul]; rfl }
    (LinearMap.ext fun k ↦ by change aug G (k • (1 : MA G)) = k; simp)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun r ↦ by
      change Submodule.Quotient.mk ((aug G r) • (1 : MA G)) = Submodule.Quotient.mk r
      rw [Submodule.Quotient.eq]
      suffices h : r - (aug G r) • (1 : MA G) ∈ augSub G (MA G) by simpa using neg_mem h
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ => rw [map_add, add_smul, add_sub_add_comm]; exact add_mem h₁ h₂
      | single g a =>
          rw [MonoidAlgebra.augmentation_single,
            show MonoidAlgebra.single g a - a • (1 : MA G) =
              (MonoidAlgebra.of ℤ G g - 1) • (a • (1 : MA G)) by
                rw [smul_eq_mul, sub_mul, one_mul, mul_smul_comm, mul_one, MonoidAlgebra.smul_of]]
          exact Submodule.subset_span ⟨g, _, rfl⟩)

theorem trace_coinvFinRG {θ : MulAut G} {k : ℕ}
    (τ : (Fin k → MA G) →ₛₗ[θRH θ] (Fin k → MA G))
    (hτ : ∀ i j : Fin k, aug G (τ (Pi.single i 1) j) = if i = j then 1 else 0) :
    Module.Finite ℚ (ℚ ⊗[ℤ] Coinv G (Fin k → MA G)) ∧
    LinearMap.trace ℚ (ℚ ⊗[ℤ] Coinv G (Fin k → MA G)) (liftQ (hσ_θ θ) τ) = (k : ℚ) := by
  let e := (coinvPiEquiv k (MA G)).trans (LinearEquiv.piCongrRight fun _ ↦ coinvRGEquiv)
  have : Module.Free ℤ (Coinv G (Fin k → MA G)) := Module.Free.of_equiv e.symm
  have : Module.Finite ℤ (Coinv G (Fin k → MA G)) := Module.Finite.equiv e.symm
  let b := (Pi.basisFun ℤ (Fin k)).map e.symm
  have hid : coinvMap (hσ_θ θ) τ = .id := LinearMap.ext fun q ↦
    e.injective <| Submodule.Quotient.induction_on _ q fun v ↦ funext fun j ↦ by
      change aug G (τ v j) = _
      have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : MA G) :=
        funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      simp only [Finset.sum_apply, map_sum]
      have hterm (i : Fin k) :
          aug G (τ (v i • Pi.single i 1) j) = if i = j then aug G (v i) else 0 := by
        rw [map_smulₛₗ, Pi.smul_apply, smul_eq_mul, map_mul, aug_mapDomainRH, hτ i j]
        split_ifs <;> simp
      simp_rw [hterm]; simp; rfl
  refine ⟨Module.Finite.of_basis (b.baseChange ℚ), ?_⟩
  change LinearMap.trace ℚ _ ((coinvMap (hσ_θ θ) τ).baseChange ℚ) = _
  rw [hid, LinearMap.trace_baseChange, LinearMap.trace_eq_matrix_trace ℤ b, LinearMap.toMatrix_id]
  simp

private noncomputable def coinvREEquiv :
    Coinv c.G (ResG c c.RE) ≃ₗ[ℤ] MA (Multiplicative (ZMod c.p)) := by
  have : NeZero c.p := ⟨c.hp.ne_zero⟩
  let Q := Multiplicative (ZMod c.p)
  let fwd : Coinv c.G (ResG c c.RE) →ₗ[ℤ] MA Q :=
    Submodule.liftQ (augSub c.G _)
      { toFun := fun x ↦ c.projRH x.val, map_add' := fun _ _ ↦ map_add c.projRH _ _,
        map_smul' := fun k x ↦ map_zsmul c.projRH k x.val }
      (by
        rw [augSub, Submodule.span_le]; rintro _ ⟨g, x, rfl⟩
        change c.projRH (c.inlRH (MonoidAlgebra.of ℤ c.G g - 1) * x.val) = 0
        rw [map_mul, map_sub, map_one, map_sub, map_one,
          show c.projRH (c.inlRH (MonoidAlgebra.of ℤ c.G g)) = 1 by
            change MonoidAlgebra.mapDomain CyclicExt.toZMod
              (MonoidAlgebra.mapDomain CyclicExt.inl (MonoidAlgebra.single g 1)) =
              MonoidAlgebra.single (1 : Q) 1
            rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
              CyclicExt.toZMod_inl],
          sub_self, zero_mul])
  let bwd : MA Q →ₗ[ℤ] Coinv c.G (ResG c c.RE) :=
    (Finsupp.linearCombination ℤ fun q : Q ↦
      (Submodule.Quotient.mk (⟨MonoidAlgebra.of ℤ c.E
        (c.gen ^ (Multiplicative.toAdd q).val)⟩ : ResG c c.RE) : Coinv c.G _)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hbwd (q : Q) (a : ℤ) : bwd (MonoidAlgebra.single q a) =
      a • (Submodule.Quotient.mk (⟨MonoidAlgebra.of ℤ c.E
        (c.gen ^ (Multiplicative.toAdd q).val)⟩ : ResG c c.RE) : Coinv c.G _) :=
    Finsupp.linearCombination_single ℤ a q
  refine LinearEquiv.ofLinearMap fwd bwd
    (MonoidAlgebra.lhom_ext' fun q ↦ LinearMap.ext fun a ↦ ?_)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun ⟨r⟩ ↦ ?_)
  · simp only [comp_apply, LinearMap.id_apply, MonoidAlgebra.lsingle_apply]
    rw [hbwd, map_smul, ← MonoidAlgebra.smul_of]; congr 1
    change MonoidAlgebra.mapDomain CyclicExt.toZMod
      (MonoidAlgebra.single (c.gen ^ (Multiplicative.toAdd q).val) 1) = MonoidAlgebra.single q 1
    rw [MonoidAlgebra.mapDomain_single, map_pow, CyclicExt.toZMod_gen]
    congr 1; rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · simp only [comp_apply, LinearMap.id_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact map_zero (bwd.comp fwd)
    | add a b h₁ h₂ =>
        have hmk : (Submodule.Quotient.mk (⟨a + b⟩ : ResG c c.RE) : Coinv c.G _) =
            Submodule.Quotient.mk ⟨a⟩ + Submodule.Quotient.mk ⟨b⟩ := rfl
        rw [hmk, map_add, map_add, h₁, h₂]
    | single e a =>
        have hρ : c.projRH (MonoidAlgebra.single e a) =
            MonoidAlgebra.single (Multiplicative.ofAdd (e.snd.val : ZMod c.p)) a := by
          change MonoidAlgebra.mapDomain CyclicExt.toZMod (MonoidAlgebra.single e a) = _
          conv_lhs => rw [CyclicExt.eq_inl_mul_gen_pow c.hp.one_lt e]
          rw [MonoidAlgebra.mapDomain_single, map_mul, map_pow, CyclicExt.toZMod_gen,
            CyclicExt.toZMod_inl, one_mul, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        change bwd (c.projRH (MonoidAlgebra.single e a)) = _
        rw [hρ, hbwd, toAdd_ofAdd, ZMod.val_natCast_of_lt e.snd.isLt,
          show a • (Submodule.Quotient.mk (⟨MonoidAlgebra.of ℤ c.E (c.gen ^ e.snd.val)⟩ :
              ResG c c.RE) : Coinv c.G _) =
            Submodule.Quotient.mk ⟨MonoidAlgebra.single (c.gen ^ e.snd.val) a⟩ by
            change Submodule.Quotient.mk (⟨a • MonoidAlgebra.of ℤ c.E _⟩ : ResG c c.RE) = _
            rw [MonoidAlgebra.smul_of], Submodule.Quotient.eq]
        suffices hmem : (⟨MonoidAlgebra.single e a⟩ : ResG c c.RE) -
            ⟨MonoidAlgebra.single (c.gen ^ e.snd.val) a⟩ ∈ augSub c.G _ by simpa using neg_mem hmem
        rw [show (⟨MonoidAlgebra.single e a⟩ : ResG c c.RE) -
            ⟨MonoidAlgebra.single (c.gen ^ e.snd.val) a⟩ =
            (MonoidAlgebra.of ℤ c.G e.fst - 1) •
              ⟨MonoidAlgebra.single (c.gen ^ e.snd.val) a⟩ from ResG.ext <| by
          change MonoidAlgebra.single e a - _ =
            c.inlRH (MonoidAlgebra.of ℤ c.G e.fst - 1) * MonoidAlgebra.single (c.gen ^ e.snd.val) a
          rw [map_sub, map_one, sub_mul, one_mul]; congr 1
          change _ = MonoidAlgebra.mapDomain CyclicExt.inl (MonoidAlgebra.single e.fst 1) * _
          rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul,
            CyclicExt.inl_mul_gen_pow c.hp.one_lt e.fst e.snd]]
        exact Submodule.subset_span ⟨e.fst, _, rfl⟩

theorem trace_coinvActGen_eq_zero {M : Type} [AddCommGroup M] [Module c.RE M]
    [Module.Projective c.RE M] [Module.Finite c.RE M] :
    Module.Finite ℚ (ℚ ⊗[ℤ] Coinv c.G (ResG c M)) ∧
    LinearMap.trace ℚ (ℚ ⊗[ℤ] Coinv c.G (ResG c M))
      (liftQ (hσ_θ c.θ) (resGActGen (c := c) M)) = 0 := by
  classical
  have : Fact c.p.Prime := ⟨c.hp⟩
  let Q := Multiplicative (ZMod c.p); let RQ := MA Q
  obtain ⟨N, s0, hs0⟩ := Module.Finite.exists_fin' c.RE M
  obtain ⟨i0, hsi0⟩ := s0.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs0)
  obtain ⟨A, hA_idem, hA_eq⟩ := exists_idempotent_matrix (i0.comp s0)
    (by change i0.comp ((s0.comp i0).comp s0) = _; rw [hsi0, id_comp])
  let ePi : Coinv c.G (ResG c (Fin N → c.RE)) ≃ₗ[ℤ] Coinv c.G (Fin N → ResG c c.RE) :=
    LinearEquiv.ofLinearMap
      (coinvMap hσ_id (resGPiEquiv (c := c) N c.RE).toLinearMap)
      (coinvMap hσ_id (resGPiEquiv (c := c) N c.RE).symm.toLinearMap)
      (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
      (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
  let eF := ePi.trans ((coinvPiEquiv N _).trans (LinearEquiv.piCongrRight fun _ ↦ coinvREEquiv))
  have heF (u : Fin N → c.RE) (j : Fin N) : eF (Submodule.Quotient.mk ⟨u⟩) j = c.projRH (u j) := rfl
  let i : Coinv c.G (ResG c M) →ₗ[ℤ] (Fin N → RQ) :=
    eF.toLinearMap.comp (coinvMap hσ_id (resGMap i0))
  let s : (Fin N → RQ) →ₗ[ℤ] Coinv c.G (ResG c M) :=
    (coinvMap hσ_id (resGMap s0)).comp eF.symm.toLinearMap
  have hsi : s.comp i = .id :=
    LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      change coinvMap hσ_id (resGMap s0) (eF.symm (eF (Submodule.Quotient.mk ⟨i0 x.val⟩))) = _
      rw [eF.symm_apply_apply]
      change Submodule.Quotient.mk (ResG.mk ((s0.comp i0) x.val)) = _; rw [hsi0]; rfl
  let AQ := A.map c.projRH
  have his : i.comp s = (vecMulLin AQ).restrictScalars ℤ := LinearMap.ext fun v ↦ by
    obtain ⟨⟨u⟩, hu⟩ := Submodule.Quotient.mk_surjective _ (eF.symm v)
    have hv : v = fun j ↦ c.projRH (u j) := funext fun j ↦ by
      have := congrFun (eF.apply_symm_apply v) j; rw [← hu, heF] at this; exact this.symm
    funext j; simp only [comp_apply, i, s, LinearEquiv.coe_coe, ← hu]
    change eF (Submodule.Quotient.mk ⟨(i0.comp s0) u⟩) j = ∑ k, v k * c.projRH (A k j)
    rw [heF, ← hA_eq]; change c.projRH (∑ k, u k * A k j) = _; rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, hv]
  let q₀ : Q := Multiplicative.ofAdd (1 : ZMod c.p)
  have hq₀ : q₀ ≠ 1 := fun h ↦ (one_ne_zero : (1 : ZMod c.p) ≠ 0)
    (by simpa [q₀] using congrArg Multiplicative.toAdd h)
  have ht : i.comp (coinvMap (hσ_θ c.θ) (resGActGen M)) = (leftMulQ N q₀).comp i :=
    LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ funext fun j ↦ by
      change eF (Submodule.Quotient.mk ⟨i0 (MonoidAlgebra.of ℤ c.E c.gen • x.val)⟩) j =
        MonoidAlgebra.of ℤ Q q₀ * eF (Submodule.Quotient.mk ⟨i0 x.val⟩) j
      rw [heF, heF, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]; congr 1
      change MonoidAlgebra.mapDomain CyclicExt.toZMod (MonoidAlgebra.single c.gen 1) =
        MonoidAlgebra.single q₀ 1
      rw [MonoidAlgebra.mapDomain_single, CyclicExt.toZMod_gen]
  have : Module.Finite ℚ (ℚ ⊗[ℤ] (Fin N → RQ)) := Module.Finite.of_basis
    ((Pi.basis fun _ : Fin N ↦
      Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv ℤ).symm).baseChange ℚ)
  refine ⟨Module.Finite.of_surjective (s.baseChange ℚ) fun x ↦ ⟨i.baseChange ℚ x, by
      rw [← comp_apply, ← LinearMap.baseChange_comp, hsi, LinearMap.baseChange_id,
        LinearMap.id_apply]⟩,
    trace_baseChange_eq_zero_of_summand c.hp hq₀ i s hsi AQ (by rw [← Matrix.map_mul, hA_idem])
      his _ ht⟩

end ResGCoinv

section Syzygy

theorem ses_of_range_eq_ker {R M N P : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : range f = ker g) :
    ∃ (i : ker f →ₗ[R] M) (π : M →ₗ[R] ker g),
      Function.Injective i ∧ Function.Surjective π ∧ range i = ker π :=
  let π := f.codRestrict _ fun x ↦ h ▸ mem_range_self f x
  ⟨(ker f).subtype, π, Submodule.subtype_injective _,
    fun ⟨_, hy⟩ ↦ let ⟨x, hx⟩ := h.symm ▸ hy; ⟨x, Subtype.ext hx⟩,
    by rw [Submodule.range_subtype, LinearMap.ker_codRestrict]⟩

private abbrev pRank (r1 r2 : ℕ) : ℕ → ℕ
  | 0 => 1 | 1 => r1 | 2 => r2 | _ + 3 => 0

private abbrev PMod (G : Type) (r1 r2 n : ℕ) : Type := Fin (pRank r1 r2 n) → MA G

private def Syz {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n) (ε : C 0 →ₗ[R] M) : ℕ → Type
  | 0 => M | 1 => ker ε | k + 2 => ker (d k)

instance instAddCommGroupSyz {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n) (ε : C 0 →ₗ[R] M) (n : ℕ) : AddCommGroup (Syz d ε n) :=
  match n with
  | 0 => ‹AddCommGroup M› | 1 => inferInstanceAs (AddCommGroup (ker ε))
  | k + 2 => inferInstanceAs (AddCommGroup (ker (d k)))

instance instModuleSyz {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n) (ε : C 0 →ₗ[R] M) (n : ℕ) : Module R (Syz d ε n) :=
  match n with
  | 0 => ‹Module R M› | 1 => inferInstanceAs (Module R (ker ε))
  | k + 2 => inferInstanceAs (Module R (ker (d k)))

theorem syz_ses {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n, C (n + 1) →ₗ[R] C n) (ε : C 0 →ₗ[R] M) (hε : Function.Surjective ε)
    (h0 : range (d 0) = ker ε) (hs : ∀ n, range (d (n + 1)) = ker (d n)) :
    ∀ k, ∃ (i : Syz d ε (k + 1) →ₗ[R] C k) (π : C k →ₗ[R] Syz d ε k),
      Function.Injective i ∧ Function.Surjective π ∧ range i = ker π
  | 0 => ⟨(ker ε).subtype, ε, Submodule.subtype_injective _, hε, Submodule.range_subtype _⟩
  | 1 => ses_of_range_eq_ker (d 0) ε h0
  | m + 2 => ses_of_range_eq_ker (d (m + 1)) (d m) (hs m)

private structure SyzNode (c : ExtCtx) (Ps Qs : ℕ → Type) [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)]
    (k : ℕ) : Type 1 where
  K : Type
  [instAdd : AddCommGroup K]
  [instMod : Module c.RE K]
  hFin : k ≤ 2 * c.p → StEquiv (MA c.G) true (ResG c K) (Ps k)
  hProj : k ≤ 2 * c.p → StEquiv c.RE false K (Qs k)
  hSub : 2 * c.p < k → Subsingleton K

instance instAddCommGroupSyzNode {c : ExtCtx} {Ps Qs : ℕ → Type} [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)] {k : ℕ}
    (n : SyzNode c Ps Qs k) : AddCommGroup n.K := n.instAdd

instance instModuleSyzNode {c : ExtCtx} {Ps Qs : ℕ → Type} [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)] {k : ℕ}
    (n : SyzNode c Ps Qs k) : Module c.RE n.K := n.instMod

private structure SyzStep (c : ExtCtx) (Ps Qs : ℕ → Type) [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)]
    (k : ℕ) (cur : SyzNode c Ps Qs k) : Type 1 where
  C : Type
  [instAddC : AddCommGroup C]
  [instModC : Module c.RE C]
  [instProjC : Module.Projective c.RE C]
  [instFinC : Module.Finite c.RE C]
  proj : C →ₗ[c.RE] cur.K
  proj_surj : Function.Surjective proj
  next : SyzNode c Ps Qs (k + 1)
  incl : next.K →ₗ[c.RE] C
  incl_inj : Function.Injective incl
  incl_range : range incl = ker proj
  hZeroC : 2 * c.p < k → Subsingleton C

instance instAddCommGroupSyzStep {c : ExtCtx} {Ps Qs : ℕ → Type} [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)] {k : ℕ}
    {cur : SyzNode c Ps Qs k} (st : SyzStep c Ps Qs k cur) : AddCommGroup st.C := st.instAddC

instance instModuleSyzStep {c : ExtCtx} {Ps Qs : ℕ → Type} [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)] {k : ℕ}
    {cur : SyzNode c Ps Qs k} (st : SyzStep c Ps Qs k cur) : Module c.RE st.C := st.instModC

instance instProjectiveSyzStep {c : ExtCtx} {Ps Qs : ℕ → Type} [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)] {k : ℕ}
    {cur : SyzNode c Ps Qs k} (st : SyzStep c Ps Qs k cur) :
    Module.Projective c.RE st.C := st.instProjC

instance instFiniteSyzStep {c : ExtCtx} {Ps Qs : ℕ → Type} [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)] {k : ℕ}
    {cur : SyzNode c Ps Qs k} (st : SyzStep c Ps Qs k cur) :
    Module.Finite c.RE st.C := st.instFinC

private noncomputable def syzRec {c : ExtCtx} {Ps Qs : ℕ → Type} [∀ n, AddCommGroup (Ps n)]
    [∀ n, Module (MA c.G) (Ps n)] [∀ n, AddCommGroup (Qs n)] [∀ n, Module c.RE (Qs n)]
    (base : SyzNode c Ps Qs 0) (stepOf : ∀ k (cur : SyzNode c Ps Qs k), SyzStep c Ps Qs k cur) :
    ∀ k : ℕ, SyzNode c Ps Qs k
  | 0 => base
  | k + 1 => (stepOf k (syzRec base stepOf k)).next

theorem range_d0_eq_ker_augMap {G : Type} [Group G] {r1 : ℕ}
    (d0 : (Fin r1 → MA G) →ₗ[MA G] MA G) (hεd0 : ∀ x, aug G (d0 x) = 0)
    (hgen : ∀ g : G, ∃ y : Fin r1 → MA G, d0 y = MonoidAlgebra.of ℤ G g - 1) :
    range d0 = ker (TrivMod.augMap (R := ℤ) (G := G)) := by
  have hlift (r : MA G) : ∃ y, d0 y = r - (aug G r) • (1 : MA G) := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ h₁ h₂ =>
        rcases h₁ with ⟨y₁, hy₁⟩; rcases h₂ with ⟨y₂, hy₂⟩
        exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂, map_add, add_smul]; abel⟩
    | single g a =>
        rcases hgen g with ⟨y, hy⟩
        exact ⟨a • y, by rw [map_zsmul, hy, smul_sub, MonoidAlgebra.smul_of,
          MonoidAlgebra.augmentation_single]⟩
  ext r
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ mem_ker.mpr (TrivMod.ext (by
    rw [TrivMod.augMap_apply, TrivMod.of_val, ← aug_eq_augHom, hεd0]; rfl)), fun hr ↦ ?_⟩
  rcases hlift r with ⟨y, hy⟩
  have h0 : aug G r = 0 := by
    rw [aug_eq_augHom]
    exact congrArg TrivMod.val (mem_ker.mp hr)
  rw [h0, zero_smul, sub_zero] at hy
  exact ⟨y, hy⟩

end Syzygy

@[ext]
private structure CompMod {RH RG : Type} [NonAssocSemiring RH] [NonAssocSemiring RG]
    (f : RH →+* RG) (M : Type) : Type where
  val : M

private instance instAddCommGroupCompMod {RH RG : Type} [NonAssocSemiring RH] [NonAssocSemiring RG]
    {f : RH →+* RG} {M : Type} [AddCommGroup M] : AddCommGroup (CompMod f M) where
  zero := ⟨0⟩; add a b := ⟨a.1 + b.1⟩; neg a := ⟨-a.1⟩; sub a b := ⟨a.1 - b.1⟩
  nsmul n a := ⟨n • a.1⟩; zsmul n a := ⟨n • a.1⟩
  add_assoc _ _ _ := CompMod.ext (add_assoc _ _ _); zero_add _ := CompMod.ext (zero_add _)
  add_zero _ := CompMod.ext (add_zero _); add_comm _ _ := CompMod.ext (add_comm _ _)
  neg_add_cancel _ := CompMod.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := CompMod.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := CompMod.ext (zero_nsmul _); nsmul_succ _ _ := CompMod.ext (succ_nsmul _ _)
  zsmul_zero' _ := CompMod.ext (zero_zsmul _)
  zsmul_succ' _ _ := CompMod.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := CompMod.ext (SubNegMonoid.zsmul_neg' _ _)

private instance instModuleCompMod {RH RG : Type} [Ring RH] [Ring RG] (f : RH →+* RG)
    (M : Type) [AddCommGroup M] [Module RG M] : Module RH (CompMod f M) where
  smul r x := ⟨f r • x.val⟩
  one_smul x := CompMod.ext <| by change f 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul r s x := CompMod.ext <| by
    change f (r * s) • x.val = f r • (f s • x.val); rw [map_mul, mul_smul]
  smul_zero _ := CompMod.ext (smul_zero _)
  smul_add _ _ _ := CompMod.ext (smul_add _ _ _)
  add_smul r s x := CompMod.ext <| by
    change f (r + s) • x.val = f r • x.val + f s • x.val; rw [map_add, add_smul]
  zero_smul x := CompMod.ext <| by change f 0 • x.val = 0; rw [map_zero, zero_smul]

private theorem transport_res_mulEquiv {G H : Type} [Group G] [Group H] {b : ℕ}
    (e : G ≃* H) (res : BoundedProjRes (MA G) (TrivMod ℤ G) b) :
    Nonempty (BoundedProjRes (MA H) (TrivMod ℤ H) b) := by
  classical
  let RG := MA G; let RH := MA H
  let rHom : RG →+* RH := MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom
  let rSymm : RH →+* RG := MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom
  have hr_symm (u : RG) : rSymm (rHom u) = u := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single g a =>
      change MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.mapDomain e (MonoidAlgebra.single g a)) =
        MonoidAlgebra.single g a
      simp
  have hsymm_r (v : RH) : rHom (rSymm v) = v := by
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single h a =>
      change MonoidAlgebra.mapDomain e (MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.single h a)) =
        MonoidAlgebra.single h a
      simp
  let C' (n : ℕ) : Type := CompMod rSymm (res.C n)
  have hProj (n : ℕ) : Module.Projective RH (C' n) := by
    obtain ⟨s, hs⟩ := Module.projective_def.mp (res.instProj n)
    let eTo : C' n →ₗ[RH] (res.C n →₀ RH) :=
      { toFun := fun x ↦ (s x.val).mapRange rHom (map_zero _)
        map_add' := fun x y ↦ Finsupp.ext fun _ ↦ by
          change rHom (s (x + y).val _) = rHom (s x.val _) + rHom (s y.val _)
          have hxy : (x + y).val = x.val + y.val := rfl
          rw [hxy, map_add, Finsupp.add_apply, map_add]
        map_smul' := fun r x ↦ Finsupp.ext fun _ ↦ by
          change rHom (s (rSymm r • x.val) _) = r * rHom (s x.val _)
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, hsymm_r] }
    let eFrom : (res.C n →₀ RH) →ₗ[RH] C' n :=
      { toFun := fun w ↦ ⟨Finsupp.linearCombination RG id (w.mapRange rSymm (map_zero _))⟩
        map_add' := fun x y ↦ CompMod.ext <| by
          change Finsupp.linearCombination RG id ((x + y).mapRange rSymm (map_zero _)) =
            Finsupp.linearCombination RG id (x.mapRange rSymm (map_zero _)) +
            Finsupp.linearCombination RG id (y.mapRange rSymm (map_zero _))
          have hadd : (x + y).mapRange rSymm (map_zero _) =
              x.mapRange rSymm (map_zero _) + y.mapRange rSymm (map_zero _) :=
            Finsupp.ext fun a ↦ by
              simp only [Finsupp.mapRange_apply, Finsupp.add_apply, map_add]
          rw [hadd, map_add]
        map_smul' := fun r w ↦ CompMod.ext <| by
          change Finsupp.linearCombination RG id ((r • w).mapRange rSymm (map_zero _)) =
            rSymm r • Finsupp.linearCombination RG id (w.mapRange rSymm (map_zero _))
          have hsmul : (r • w).mapRange rSymm (map_zero _) =
              rSymm r • w.mapRange rSymm (map_zero _) :=
            Finsupp.ext fun a ↦ by
              simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
          rw [hsmul, map_smul] }
    refine Module.Projective.of_split eTo eFrom (LinearMap.ext fun x ↦ CompMod.ext ?_)
    change Finsupp.linearCombination RG id
      (((s x.val).mapRange rHom (map_zero _)).mapRange rSymm (map_zero _)) = x.val
    rw [show ((s x.val).mapRange rHom (map_zero _)).mapRange rSymm (map_zero _) = s x.val from
      Finsupp.ext fun _ ↦ by simp [hr_symm]]
    simpa using hs x.val
  let d' (n : ℕ) : C' (n + 1) →ₗ[RH] C' n :=
    { toFun := fun x ↦ ⟨res.dC n x.val⟩
      map_add' := fun _ _ ↦ CompMod.ext (map_add _ _ _)
      map_smul' := fun r x ↦ CompMod.ext (map_smul (res.dC n) (rSymm r) x.val) }
  let ε' : C' 0 →ₗ[RH] TrivMod ℤ H :=
    { toFun := fun x ↦ TrivMod.of (res.εC x.val).val
      map_add' := fun x y ↦ TrivMod.ext <| by
        change (res.εC (x.val + y.val)).val = (res.εC x.val).val + (res.εC y.val).val
        rw [map_add]; rfl
      map_smul' := fun r x ↦ TrivMod.ext (by
        change (res.εC (rSymm r • x.val)).val =
          PaperLib.MonoidAlgebra.augmentationHom ℤ H r * (res.εC x.val).val
        rw [map_smul, TrivMod.smul_val, ← aug_eq_augHom, aug_mapDomainRH, aug_eq_augHom]) }
  refine ⟨{ C := C', instProj := hProj, dC := d', εC := ε'
            hεC_surj := fun y ↦ let ⟨x, hx⟩ := res.hεC_surj (TrivMod.of y.val)
              ⟨⟨x⟩, TrivMod.ext (by simpa [ε'] using congrArg TrivMod.val hx)⟩
            hexC0 := ?_, hexCs := ?_, hSub := fun n hn ↦ by
              have := res.hSub n hn
              exact Function.Injective.subsingleton (f := CompMod.val) fun _ _ h ↦ CompMod.ext h }⟩
  · ext x; refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hy]
      change ε' (d' 0 y) = 0
      exact TrivMod.ext (congrArg (TrivMod.val (R := ℤ) (G := G)) (res.εC_dC_zero y.val))
    · have hx' : x.val ∈ ker res.εC := mem_ker.mpr (TrivMod.ext <|
        congrArg (TrivMod.val (R := ℤ) (G := H)) (mem_ker.mp hx : ε' x = 0))
      obtain ⟨y, hy⟩ := (SetLike.ext_iff.mp res.hexC0 x.val).mpr hx'
      exact ⟨⟨y⟩, CompMod.ext hy⟩
  · intro n; ext x; refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hy]
      exact mem_ker.mpr (CompMod.ext <| mem_ker.mp <| res.hexCs n ▸ mem_range_self _ y.val)
    · have hx' : x.val ∈ ker (res.dC n) := congrArg CompMod.val (mem_ker.mp hx)
      obtain ⟨y, hy⟩ := (res.hexCs n).symm ▸ hx'
      exact ⟨⟨y⟩, CompMod.ext hy⟩

private theorem bounded_proj_res_cyclicExt (c : ExtCtx) (hE_tf : IsMulTorsionFree c.E)
    (resG : BoundedProjRes (MA c.G) (TrivMod ℤ c.G) 2) :
    Nonempty (BoundedProjRes c.RE (TrivMod ℤ c.E) (2 * c.p)) := by
  let inlHom : c.G →* c.E := CyclicExt.inl (hn := c.hp.pos) (hθz := c.hθz) (hθn := c.hθp)
  let Gsub : Subgroup c.E := inlHom.range
  let eG : c.G ≃* Gsub :=
    MulEquiv.ofBijective (inlHom.codRestrict Gsub fun g ↦ ⟨g, rfl⟩)
      ⟨fun _ _ h ↦ CyclicExt.inl_injective (congrArg Subtype.val h),
       fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  let toZ : c.E →* Multiplicative (ZMod c.p) :=
    CyclicExt.toZMod (hn := c.hp.pos) (hθz := c.hθz) (hθn := c.hθp)
  have hker : toZ.ker = Gsub := by
    ext x; exact (CyclicExt.mem_range_inl_iff_toZMod_eq_one x).symm
  have : NeZero c.p := ⟨c.hp.ne_zero⟩
  let ψ : Multiplicative (ZMod c.p) → c.E := fun q ↦ ⟨1, ⟨(Multiplicative.toAdd q).val, by
    exact ZMod.val_lt _⟩⟩
  have hψ : Function.RightInverse ψ toZ := fun q ↦ by
    apply Multiplicative.toAdd.injective
    rw [CyclicExt.toZMod_apply]
    simp [ψ]
  let eQ : c.E ⧸ toZ.ker ≃* Multiplicative (ZMod c.p) :=
    QuotientGroup.quotientKerEquivOfRightInverse toZ ψ hψ
  have hidx : Gsub.index = c.p := by
    rw [← hker]
    calc toZ.ker.index = Nat.card (c.E ⧸ toZ.ker) := rfl
      _ = Nat.card (Multiplicative (ZMod c.p)) := Nat.card_congr eQ.toEquiv
      _ = Nat.card (ZMod c.p) := Nat.card_congr Multiplicative.toAdd
      _ = c.p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have : Gsub.FiniteIndex := ⟨by rw [hidx]; exact c.hp.ne_zero⟩
  obtain ⟨resGsub⟩ := transport_res_mulEquiv eG resG
  exact (PaperLib.GroupTheory.Cohomology.exists_bounded_proj_res hE_tf Gsub resGsub).map
    fun r ↦ r.mono (by rw [hidx, mul_comm])

theorem euler_char_aux (c : ExtCtx) (hE_tf : IsMulTorsionFree c.E) {r1 r2 : ℕ}
    (d0 : (Fin r1 → MA c.G) →ₗ[MA c.G] MA c.G) (d1 : (Fin r2 → MA c.G) →ₗ[MA c.G] (Fin r1 → MA c.G))
    (hεd0 : ∀ x, aug c.G (d0 x) = 0)
    (hgen : ∀ g : c.G, ∃ y : Fin r1 → MA c.G, d0 y = MonoidAlgebra.of ℤ c.G g - 1)
    (hd1_inj : Function.Injective d1) (hex1 : range d1 = ker d0)
    (τ1 : (Fin r1 → MA c.G) →ₛₗ[θRH c.θ] (Fin r1 → MA c.G))
    (τ2 : (Fin r2 → MA c.G) →ₛₗ[θRH c.θ] (Fin r2 → MA c.G))
    (hτ0 : ∀ x, θRH c.θ (d0 x) = d0 (τ1 x)) (hτ1 : ∀ x, τ1 (d1 x) = d1 (τ2 x))
    (hτ1_aug : ∀ i j : Fin r1, aug c.G (τ1 (Pi.single i 1) j) = if i = j then 1 else 0)
    (hτ2_aug : ∀ i j : Fin r2, aug c.G (τ2 (Pi.single i 1) j) = if i = j then 1 else 0) :
    (1 : ℤ) - (r1 : ℤ) + (r2 : ℤ) = 0 := by
  let RG := MA c.G
  let P (n : ℕ) := PMod c.G r1 r2 n
  let dP : ∀ n, P (n + 1) →ₗ[RG] P n
    | 0 => LinearMap.pi fun _ ↦ d0 | 1 => d1 | _ + 2 => 0
  let εP : P 0 →ₗ[RG] TrivMod ℤ c.G := TrivMod.augMap.comp (LinearMap.proj 0)
  have hεP_surj : Function.Surjective εP := fun y ↦
    ⟨fun _ ↦ y.val • (1 : RG), TrivMod.ext <| by
      change PaperLib.MonoidAlgebra.augmentationHom ℤ c.G (y.val • (1 : RG)) = y.val
      rw [← aug_eq_augHom]; simp⟩
  have hexP0 : range (dP 0) = ker εP := by
    have h0 := range_d0_eq_ker_augMap d0 hεd0 hgen
    ext v; constructor
    · rintro ⟨x, rfl⟩
      exact mem_ker.mpr (TrivMod.ext (by
        change PaperLib.MonoidAlgebra.augmentationHom ℤ c.G (d0 x) = 0
        rw [← aug_eq_augHom, hεd0]))
    · intro hv
      obtain ⟨x, hx⟩ := h0.symm ▸ (mem_ker.mpr (mem_ker.mp hv) : v 0 ∈ ker TrivMod.augMap)
      exact ⟨x, funext fun i ↦ by rw [Fin.eq_zero i]; exact hx⟩
  have hexPs (n : ℕ) : range (dP (n + 1)) = ker (dP n) := match n with
    | 0 => by
        rw [hex1]; ext x
        exact ⟨fun hx ↦ mem_ker.mpr (funext fun _ ↦ mem_ker.mp hx),
          fun hx ↦ mem_ker.mpr (congrFun (mem_ker.mp hx) 0)⟩
    | 1 => by
        change range (0 : P 3 →ₗ[RG] (Fin r2 → RG)) = ker d1
        rw [LinearMap.range_zero, LinearMap.ker_eq_bot.mpr hd1_inj]
    | _ + 2 => by ext x; simp [dP, Subsingleton.elim x 0]
  obtain ⟨C, _, _, _, _, dC, εC, hεC_surj, hexC0, hexCs, hZeroC⟩ :
      ∃ (C : ℕ → Type) (_ : ∀ n, AddCommGroup (C n)) (_ : ∀ n, Module c.RE (C n))
        (_ : ∀ n, Module.Projective c.RE (C n)) (_ : ∀ n, Module.Finite c.RE (C n))
        (dC : ∀ n, C (n + 1) →ₗ[c.RE] C n) (εC : C 0 →ₗ[c.RE] TrivMod ℤ c.E),
        Function.Surjective εC ∧ range (dC 0) = ker εC ∧
        (∀ n, range (dC (n + 1)) = ker (dC n)) ∧ (∀ n, 2 * c.p < n → Subsingleton (C n)) := by
    let resG : BoundedProjRes RG (TrivMod ℤ c.G) 2 :=
      { C := P, dC := dP, εC := εP, hεC_surj := hεP_surj, hexC0 := hexP0, hexCs := hexPs,
        hSub := fun n hn ↦ match n, hn with
          | 0, h | 1, h | 2, h => by omega
          | m + 3, _ => inferInstanceAs (Subsingleton (Fin 0 → RG)) }
    obtain ⟨resQ⟩ := bounded_proj_res_cyclicExt c hE_tf resG
    let Ps := Syz dP εP; let Qs := Syz resQ.dC resQ.εC
    have hP_ses := syz_ses dP εP hεP_surj hexP0 hexPs
    have hQ_ses := syz_ses resQ.dC resQ.εC resQ.hεC_surj resQ.hexC0 resQ.hexCs
    have hPSyz_fin (k : ℕ) : Module.Finite RG (Ps k) :=
      let ⟨_, πP, _, hπP, _⟩ := hP_ses k; Module.Finite.of_surjective πP hπP
    have hQSyz_2p_proj (k : ℕ) (hk : k = 2 * c.p) : Module.Projective c.RE (Qs k) := by
      have := c.hp.two_le
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
      have : Subsingleton (resQ.C (m + 3)) := resQ.hSub (m + 3) (by omega)
      have hinj : Function.Injective (resQ.dC (m + 1)) := by
        rw [← LinearMap.ker_eq_bot, ← resQ.hexCs (m + 1), eq_bot_iff]
        rintro _ ⟨y, rfl⟩; rw [Subsingleton.elim y 0, map_zero]; rfl
      exact Module.Projective.of_equiv' (LinearEquiv.ofBijective
        ((resQ.dC (m + 1)).codRestrict _ fun x ↦ resQ.hexCs m ▸ mem_range_self _ x)
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
         fun ⟨_, hy⟩ ↦ let ⟨x, hx⟩ := (resQ.hexCs m).symm ▸ hy; ⟨x, Subtype.ext hx⟩⟩)
    let stepOf (k : ℕ) (cur : SyzNode c Ps Qs k) : SyzStep c Ps Qs k cur := by
      by_cases hlt : k < 2 * c.p
      · have : Module.Finite RG (Ps k) := hPSyz_fin k
        have : Module.Finite RG (ResG c cur.K) := finite_of_stEquiv (cur.hFin (by omega))
        have : Module.Finite c.RE cur.K := finite_of_resG_finite
        have hex_fin := Module.Finite.exists_fin' c.RE cur.K
        let m := Classical.choose hex_fin
        let π : (Fin m → c.RE) →ₗ[c.RE] cur.K := Classical.choose (Classical.choose_spec hex_fin)
        have hπ : Function.Surjective π := Classical.choose_spec (Classical.choose_spec hex_fin)
        have : Module.Projective RG (ResG c (Fin m → c.RE)) :=
          Module.Projective.of_equiv' (resGFinReEquiv m).symm
        have : Module.Finite RG (ResG c (Fin m → c.RE)) :=
          Module.Finite.equiv (resGFinReEquiv m).symm
        exact
          { C := Fin m → c.RE, proj := π, proj_surj := hπ
            next :=
              { K := ker π
                hFin := fun _ ↦ let ⟨iP, πP, hiP, hπP, hexP⟩ := hP_ses k
                  stEquiv_step (fun _ ↦ ⟨inferInstance, inferInstance⟩) (cur.hFin (by omega))
                    (resGMap (ker π).subtype) (resGMap π)
                    (fun _ _ h ↦ ResG.ext (Subtype.ext (congrArg ResG.val h)))
                    (fun y ↦ let ⟨x, hx⟩ := hπ y.val; ⟨⟨x⟩, ResG.ext hx⟩)
                    (resGMap_range_eq_ker (Submodule.range_subtype _)) iP πP hiP hπP hexP
                hProj := fun _ ↦ let ⟨iQ, πQ, hiQ, hπQ, hexQ⟩ := hQ_ses k
                  stEquiv_step (fun h ↦ by cases h) (cur.hProj (by omega)) (ker π).subtype π
                    (Submodule.subtype_injective _) hπ (Submodule.range_subtype _)
                    iQ πQ hiQ hπQ hexQ
                hSub := fun h ↦ by omega }
            incl := (ker π).subtype, incl_inj := Submodule.subtype_injective _,
            incl_range := Submodule.range_subtype _, hZeroC := fun h ↦ by omega }
      · by_cases heq : k = 2 * c.p
        · have : Module.Finite RG (Ps k) := hPSyz_fin k
          have : Module.Finite RG (ResG c cur.K) := finite_of_stEquiv (cur.hFin (by omega))
          have : Module.Finite c.RE cur.K := finite_of_resG_finite
          have : Module.Projective c.RE (Qs k) := hQSyz_2p_proj k heq
          have : Module.Projective c.RE cur.K := projective_of_stEquiv (cur.hProj (by omega))
          exact
            { C := cur.K, proj := .id, proj_surj := Function.surjective_id
              next := ⟨PUnit, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ inferInstance⟩
              incl := 0, incl_inj := fun _ _ _ ↦ Subsingleton.elim _ _,
              incl_range := by rw [LinearMap.range_zero, LinearMap.ker_id],
              hZeroC := fun h ↦ by omega }
        · have : Subsingleton cur.K := cur.hSub (by omega)
          exact
            { C := PUnit, proj := 0, proj_surj := fun y ↦ ⟨PUnit.unit, Subsingleton.elim _ y⟩
              next := ⟨PUnit, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ inferInstance⟩
              incl := 0, incl_inj := fun _ _ _ ↦ Subsingleton.elim _ _,
              incl_range := by ext x; simp [Subsingleton.elim x 0]
              hZeroC := fun _ ↦ inferInstance }
    let syz := syzRec ⟨TrivMod ℤ c.E, fun _ ↦ stEquiv_of_equiv resGTrivModEquiv,
      fun _ ↦ stEquiv_of_equiv (LinearEquiv.refl _ _), fun h ↦ by omega⟩ stepOf
    let step (n : ℕ) := stepOf n (syz n)
    let dC (n : ℕ) : (step (n + 1)).C →ₗ[c.RE] (step n).C :=
      (step n).incl.comp (step (n + 1)).proj
    let εC : (step 0).C →ₗ[c.RE] TrivMod ℤ c.E := (step 0).proj
    refine ⟨fun n ↦ (step n).C, fun n ↦ (step n).instAddC, fun n ↦ (step n).instModC,
      fun n ↦ (step n).instProjC, fun n ↦ (step n).instFinC, dC, εC, (step 0).proj_surj, ?_, ?_,
      fun n hn ↦ (step n).hZeroC hn⟩
    · ext x; constructor
      · rintro ⟨y, rfl⟩
        exact ((step 0).incl_range ▸ mem_range_self _ _ : (dC 0) y ∈ ker εC)
      · intro hx
        obtain ⟨y, hy⟩ := (step 0).incl_range.symm ▸ hx
        obtain ⟨z, hz⟩ := (step 1).proj_surj y
        exact ⟨z, by rw [← hy, ← hz]; rfl⟩
    · intro n; ext x; constructor
      · rintro ⟨y, rfl⟩
        have h0 : (step (n + 1)).proj (dC (n + 1) y) = 0 :=
          (mem_ker (f := (step (n + 1)).proj)).mp ((step (n + 1)).incl_range ▸ mem_range_self _ _)
        exact (mem_ker (f := dC n)).mpr ((congrArg (step n).incl h0).trans (map_zero _))
      · intro hx
        have h0 : (step (n + 1)).proj x = 0 :=
          (step n).incl_inj (((mem_ker (f := dC n)).mp hx).trans (map_zero _).symm)
        obtain ⟨y, hy⟩ := (step (n + 1)).incl_range.symm ▸ (mem_ker.mpr h0)
        obtain ⟨z, hz⟩ := (step (n + 2)).proj_surj y
        exact ⟨z, by rw [← hy, ← hz]; rfl⟩
  let A (n : ℕ) := ResG c (C n)
  have : ∀ n, Module.Projective RG (A n) := fun n ↦
    resG_projective_of_projective_finite (c := c) (M := C n)
  let dA (n : ℕ) : A (n + 1) →ₗ[RG] A n := resGMap (dC n)
  let εA : A 0 →ₗ[RG] ResG c (TrivMod ℤ c.E) := resGMap εC
  have hεA_surj : Function.Surjective εA := fun y ↦
    let ⟨x, hx⟩ := hεC_surj y.val; ⟨⟨x⟩, ResG.ext hx⟩
  have hexA0 : range (dA 0) = ker εA := resGMap_range_eq_ker hexC0
  have hexAs (n : ℕ) : range (dA (n + 1)) = ker (dA n) := resGMap_range_eq_ker (hexCs n)
  let τ0 : P 0 →ₛₗ[θRH c.θ] P 0 :=
    { toFun := fun v _ ↦ θRH c.θ (v 0), map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _,
      map_smul' := fun r x ↦ funext fun _ ↦ map_mul _ r (x 0) }
  let τP : ∀ n, P n →ₛₗ[θRH c.θ] P n
    | 0 => τ0 | 1 => τ1 | 2 => τ2 | _ + 3 => 0
  let tA (n : ℕ) : A n →ₛₗ[θRH c.θ] A n := resGActGen (C n)
  have htA (n : ℕ) : (dA n).comp (tA (n + 1)) = (tA n).comp (dA n) :=
    LinearMap.ext fun x ↦ ResG.ext (map_smul (dC n) _ x.val)
  have hτP (n : ℕ) : (dP n).comp (τP (n + 1)) = (τP n).comp (dP n) := match n with
    | 0 => LinearMap.ext fun x ↦ funext fun _ ↦ (hτ0 x).symm
    | 1 => LinearMap.ext fun x ↦ (hτ1 x).symm
    | _ + 2 => LinearMap.ext fun _ ↦ by simp [dP, τP]
  have hεA_t (x : A 0) : εA (tA 0 x) = εA x :=
    ResG.ext <| (TrivMod.equivBase (R := ℤ) (G := c.E)).injective <| by
      change (εC (MonoidAlgebra.of ℤ c.E c.gen • x.val)).val = _
      rw [map_smul, TrivMod.smul_val, ← aug_eq_augHom,
        MonoidAlgebra.of_apply, MonoidAlgebra.augmentation_single, one_mul]; rfl
  have hεP_τ (x : P 0) : εP (τP 0 x) = εP x :=
    (TrivMod.equivBase (R := ℤ) (G := c.G)).injective <| by
      change PaperLib.MonoidAlgebra.augmentationHom ℤ c.G (θRH c.θ (x 0)) =
        PaperLib.MonoidAlgebra.augmentationHom ℤ c.G (x 0)
      rw [← aug_eq_augHom, ← aug_eq_augHom, aug_mapDomainRH]
  have hcz {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Module RG X] [Module RG Y] [Module RG Z] {f : X →ₗ[RG] Y} {g : Y →ₗ[RG] Z}
      (h : range f = ker g) : g.comp f = 0 :=
    LinearMap.ext fun x ↦ (mem_ker (f := g)).mp (h ▸ mem_range_self f x)
  let eM := resGTrivModEquiv (c := c)
  obtain ⟨f, hfε, hf⟩ := chainMap_lift dA εA (hcz hexA0) (fun n ↦ hcz (hexAs n))
    dP εP hεP_surj hexP0 hexPs eM.toLinearMap
  obtain ⟨g, hgε, hg⟩ := chainMap_lift dP εP (hcz hexP0) (fun n ↦ hcz (hexPs n))
    dA εA hεA_surj hexA0 hexAs eM.symm.toLinearMap
  obtain ⟨sA, hsA0, hsAs⟩ := semilinear_homotopy (RingHom.id _) dA (fun n ↦ hcz (hexAs n))
    dA εA hexA0 hexAs (fun n ↦ (g n).comp (f n)) (fun _ ↦ .id)
    (fun n ↦ by rw [← comp_assoc, hg n, comp_assoc, hf n, ← comp_assoc])
    (fun _ ↦ by rw [comp_id, id_comp])
    (LinearMap.ext fun x ↦ by
      change εA (g 0 (f 0 x) - x) = 0
      rw [map_sub, ← comp_apply (f := εA), hgε, comp_apply, ← comp_apply (f := εP), hfε]; simp)
  obtain ⟨sP, hsP0, hsPs⟩ := semilinear_homotopy (RingHom.id _) dP (fun n ↦ hcz (hexPs n))
    dP εP hexP0 hexPs (fun n ↦ (f n).comp (g n)) (fun _ ↦ .id)
    (fun n ↦ by rw [← comp_assoc, hf n, comp_assoc, hg n, ← comp_assoc])
    (fun _ ↦ by rw [comp_id, id_comp])
    (LinearMap.ext fun x ↦ by
      change εP (f 0 (g 0 x) - x) = 0
      rw [map_sub, ← comp_apply (f := εP), hfε, comp_apply, ← comp_apply (f := εA), hgε]; simp)
  obtain ⟨tH, htH0, htHs⟩ := semilinear_homotopy (θRH c.θ) dA (fun n ↦ hcz (hexAs n))
    dP εP hexP0 hexPs (fun n ↦ (f n).comp (tA n)) (fun n ↦ (τP n).comp (f n))
    (fun n ↦ by rw [← comp_assoc, hf n, comp_assoc, htA n, ← comp_assoc])
    (fun n ↦ by rw [← comp_assoc, hτP n, comp_assoc, hf n, ← comp_assoc])
    (LinearMap.ext fun x ↦ by
      change εP (f 0 (tA 0 x) - τP 0 (f 0 x)) = 0
      rw [map_sub, ← comp_apply (f := εP), hfε, comp_apply, hεA_t, hεP_τ,
        ← comp_apply (f := εP), hfε, comp_apply, sub_self])
  have hτ0_aug (i j : Fin 1) : aug c.G (τ0 (Pi.single i 1) j) = if i = j then 1 else 0 := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [τ0]
  have htrA (n : ℕ) := trace_coinvActGen_eq_zero (c := c) (M := C n)
  have htr0 := trace_coinvFinRG τ0 hτ0_aug
  have htr1 := trace_coinvFinRG τ1 hτ1_aug
  have htr2 := trace_coinvFinRG τ2 hτ2_aug
  have hCP_sub (m : ℕ) : Subsingleton (ℚ ⊗[ℤ] Coinv c.G (P (m + 3))) := by
    have : Subsingleton (Coinv c.G (P (m + 3))) := (Submodule.Quotient.mk_surjective _).subsingleton
    have h0 (x : ℚ ⊗[ℤ] Coinv c.G (P (m + 3))) : x = 0 := by
      induction x using TensorProduct.inductionOn with
      | tmul _ y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
      | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
    exact ⟨fun a b ↦ by rw [h0 a, h0 b]⟩
  have : ∀ n, Module.Finite ℚ (ℚ ⊗[ℤ] Coinv c.G (A n)) := fun n ↦ (htrA n).1
  have : ∀ n, Module.Finite ℚ (ℚ ⊗[ℤ] Coinv c.G (P n)) := fun n ↦ match n with
    | 0 => htr0.1 | 1 => htr1.1 | 2 => htr2.1
    | m + 3 => have := hCP_sub m; ⟨⟨∅, Submodule.ext fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩
  have hQ_zero := hopf_trace_eq_of_homotopyEquiv
    (dA := fun n ↦ liftQ hσ_id (dA n)) (fun n ↦ by rw [liftQ_comp, hcz (hexAs n), liftQ_zero])
    (dP := fun n ↦ liftQ hσ_id (dP n)) (fun n ↦ by rw [liftQ_comp, hcz (hexPs n), liftQ_zero])
    (fA := fun n ↦ liftQ (hσ_θ c.θ) (tA n)) (fun n ↦ by rw [liftQ_comp, liftQ_comp, htA n])
    (fP := fun n ↦ liftQ (hσ_θ c.θ) (τP n)) (fun n ↦ by rw [liftQ_comp, liftQ_comp, hτP n])
    (φ := fun n ↦ liftQ hσ_id (f n)) (fun n ↦ by rw [liftQ_comp, liftQ_comp, hf n])
    (ψ := fun n ↦ liftQ hσ_id (g n)) (fun n ↦ by rw [liftQ_comp, liftQ_comp, hg n])
    (fun n ↦ liftQ hσ_id (sA n))
    (by rw [liftQ_comp, ← liftQ_id, liftQ_sub, liftQ_comp, hsA0])
    (fun n ↦ by rw [liftQ_comp, ← liftQ_id, liftQ_sub, liftQ_comp, liftQ_comp, liftQ_add, hsAs n])
    (fun n ↦ liftQ hσ_id (sP n))
    (by rw [liftQ_comp, ← liftQ_id, liftQ_sub, liftQ_comp, hsP0])
    (fun n ↦ by rw [liftQ_comp, ← liftQ_id, liftQ_sub, liftQ_comp, liftQ_comp, liftQ_add, hsPs n])
    (fun n ↦ liftQ (hσ_θ c.θ) (tH n))
    (by rw [liftQ_comp, liftQ_comp, liftQ_sub, liftQ_comp, htH0])
    (fun n ↦ by rw [liftQ_comp, liftQ_comp, liftQ_sub, liftQ_comp, liftQ_comp, liftQ_add, htHs n])
    (2 * c.p) 2 (by have := c.hp.two_le; omega)
    (by have : Subsingleton (C (2 * c.p + 1)) := hZeroC (2 * c.p + 1) (by omega)
        rw [show dA (2 * c.p) = 0 from LinearMap.ext fun ⟨x⟩ ↦ ResG.ext <| by
          rw [Subsingleton.elim x 0]; exact map_zero (dC (2 * c.p)), liftQ_zero])
    (by rw [show dP 2 = 0 from rfl, liftQ_zero])
    (fun n hn ↦ by obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; exact hCP_sub m)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hQ_zero
  change (-1 : ℚ) ^ 0 * LinearMap.trace ℚ _ (liftQ (hσ_θ c.θ) τ0) +
      (-1 : ℚ) ^ 1 * LinearMap.trace ℚ _ (liftQ (hσ_θ c.θ) τ1) +
      (-1 : ℚ) ^ 2 * LinearMap.trace ℚ _ (liftQ (hσ_θ c.θ) τ2) = _ at hQ_zero
  rw [htr0.2, htr1.2, htr2.2, Finset.sum_eq_zero fun n _ ↦ by rw [(htrA n).2, mul_zero]] at hQ_zero
  simp only [pRank] at hQ_zero
  exact Int.cast_injective (α := ℚ) (by push_cast at hQ_zero ⊢; linarith)

/-- **Euler characteristic vanishing for torsion-free cyclic extensions**: if
`E = CyclicExt θ z p` (`p` prime) is torsion-free and `G` admits a finite `2`-term free
`ℤ[G]`-resolution `0 → ℤ[G]^{r2} → ℤ[G]^{r1} → ℤ[G] → ℤ → 0` with a `θ`-semilinear
chain lift `τ` acting as the identity on `G`-coinvariants, then `1 - r1 + r2 = 0`. -/
public theorem euler_char_eq_zero_of_torsionFree_cyclicExt
    {G : Type} [Group G] (θ : MulAut G) (z : G) (p : ℕ) (hp : p.Prime)
    (hθz : θ z = z) (hθp : θ ^ p = MulAut.conj z)
    (hE_tf : IsMulTorsionFree (CyclicExt θ z p hp.pos hθz hθp)) {r1 r2 : ℕ}
    (d0 : (Fin r1 → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ G)
    (d1 : (Fin r2 → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (Fin r1 → MonoidAlgebra ℤ G))
    (hεd0 : ∀ x, MonoidAlgebra.augmentation ℤ G (d0 x) = 0)
    (hgen : ∀ g : G, ∃ y : Fin r1 → MonoidAlgebra ℤ G, d0 y = MonoidAlgebra.of ℤ G g - 1)
    (hd1_inj : Function.Injective d1) (hex1 : range d1 = ker d0)
    (τ1 : (Fin r1 → MonoidAlgebra ℤ G)
      →ₛₗ[MonoidAlgebra.mapDomainRingHom ℤ θ.toMonoidHom] (Fin r1 → MonoidAlgebra ℤ G))
    (τ2 : (Fin r2 → MonoidAlgebra ℤ G)
      →ₛₗ[MonoidAlgebra.mapDomainRingHom ℤ θ.toMonoidHom] (Fin r2 → MonoidAlgebra ℤ G))
    (hτ0 : ∀ x, MonoidAlgebra.mapDomainRingHom ℤ θ.toMonoidHom (d0 x) = d0 (τ1 x))
    (hτ1 : ∀ x, τ1 (d1 x) = d1 (τ2 x))
    (hτ1_aug : ∀ i j : Fin r1,
      MonoidAlgebra.augmentation ℤ G (τ1 (Pi.single i 1) j) = if i = j then 1 else 0)
    (hτ2_aug : ∀ i j : Fin r2,
      MonoidAlgebra.augmentation ℤ G (τ2 (Pi.single i 1) j) = if i = j then 1 else 0) :
    (1 : ℤ) - (r1 : ℤ) + (r2 : ℤ) = 0 :=
  euler_char_aux ⟨G, θ, z, p, hp, hθz, hθp⟩ hE_tf d0 d1 hεd0 hgen hd1_inj hex1
    τ1 τ2 hτ0 hτ1 hτ1_aug hτ2_aug

end TauCeti.SurfaceGroup.Orientable
