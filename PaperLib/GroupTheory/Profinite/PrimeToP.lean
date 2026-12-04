module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import PaperLib.GroupTheory.Profinite.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.Projective
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProC
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ContinuousDual
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Containment
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.IndexNotDvd
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Algebra.Group.ContinuousAut.Characteristic
import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Deviation
import TauCeti.Topology.Algebra.Group.Profinite.EmbeddingProblem.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Limit
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Burnside
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Prime-to-$p$ Profinite Quotients, Characteristic Pro-$p$ Pushouts, and Equivariant Splitting

Reusable profinite group theory for prime-to-$p$ quotients, unique normal pro-$p$ Sylow kernels,
characteristic pro-$p$ pushout extensions, Maschke $\mathbb{F}_p[\Gamma]$-splitting, and
Garuti-style equivariant pro-$p$ lifting and retraction at arbitrary rank:
1. `TauCeti.finiteGroupClassCoprime`, `ProfiniteGrp.IsPrimeToP`, `ProfiniteGrp.primeToPKernel`,
   `ProfiniteGrp.maximalPrimeToPQuotient`, and `maximalPrimeToPQuotient.continuousMap`.
2. `TauCeti.zHat.maximalPrimeToPQuotientEquivPiPadicInt` ($\widehat{\mathbb{Z}}^{(p')} \simeq
   \prod_{\ell \neq p} \mathbb{Z}_\ell$, and $\widehat{\mathbb{Z}}$ at $p = 0$).
3. `ProfiniteGrp.charProPPushout`, `exists_equivariant_leftInverse_zmod`,
   `exists_equivariant_rightInverse_zmod`, `exists_continuous_retract_of_cofinal_quotients`,
   `exists_proP_retract_of_surjective_dual`, and
   `exists_equivariant_proP_retract_of_surjective_dual`.
4. Nontrivial witnesses: `isPrimeToP_zmod_of_ne_prime`, `not_isPrimeToP_zmod_prime`,
   `isPrimeToP_zero_zmod_two`.
-/

@[expose] public section

open CategoryTheory TauCeti

universe u v w

/-! ### 1. Prime-to-$p$ Finite Group Variety and Maximal Prime-to-$p$ Quotient -/

namespace TauCeti

/-- The class of finite groups of order coprime to `p` (and all finite groups when `p = 0`). -/
def finiteGroupClassCoprime (p : ℕ) : FiniteGroupClass.{u} where
  mem H _ _ := p = 0 ∨ Nat.Coprime (Nat.card H) p
  mem_congr e := by rw [Nat.card_congr e.toEquiv]
  mem_trivial := Or.inr <| by simp
  mem_subgroup {H} _ _ hH K :=
    hH.elim Or.inl fun h ↦ Or.inr (h.coprime_dvd_left (Subgroup.card_subgroup_dvd_card K))
  mem_quotient {H} _ _ hH N _ :=
    hH.elim Or.inl fun h ↦ Or.inr (h.coprime_dvd_left (Subgroup.card_quotient_dvd_card N))
  mem_extension {H} _ _ N _ hN hQ := by
    rcases hN with rfl | hN
    · exact Or.inl rfl
    · refine hQ.elim Or.inl fun hQ ↦ Or.inr ?_
      have hmul : Nat.card (H ⧸ N) * Nat.card N = Nat.card H := by
        rw [← Subgroup.index_eq_card]; exact Subgroup.index_mul_card N
      rw [← hmul]; exact hQ.mul_left hN

/-- Raw membership in `finiteGroupClassCoprime p`. -/
@[simp, grind =] theorem finiteGroupClassCoprime_mem_iff (p : ℕ) (H : Type u) [Group H] [Finite H] :
    (finiteGroupClassCoprime.{u} p).mem H ↔ p = 0 ∨ Nat.Coprime (Nat.card H) p := Iff.rfl

/-- Universe-polymorphic membership in `finiteGroupClassCoprime p`. -/
theorem finiteGroupClassCoprime_memFinite_iff (p : ℕ) (H : Type v) [Group H] :
    (finiteGroupClassCoprime.{u} p).MemFinite H ↔
      Finite H ∧ (p = 0 ∨ Nat.Coprime (Nat.card H) p) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ ?_⟩
  · have : Finite H := h.finite; have h' := FiniteGroupClass.memFinite_iff_shrink.mp h
    exact ⟨this, by rwa [finiteGroupClassCoprime_mem_iff,
      Nat.card_congr (equivShrink.{u} H).symm] at h'⟩
  · rwa [FiniteGroupClass.memFinite_iff_shrink, finiteGroupClassCoprime_mem_iff,
      Nat.card_congr (equivShrink.{u} H).symm]

/-- At `p = 0`, `finiteGroupClassCoprime 0` coincides with the class of all finite groups. -/
@[simp] theorem finiteGroupClassCoprime_zero_eq :
    finiteGroupClassCoprime.{u} 0 = finiteGroupClassAll.{u} := by ext H _ _; simp
end TauCeti

namespace ProfiniteGrp

/-- The class of finite groups of order coprime to `p` (all finite groups when `p = 0`) is an
extension-closed variety. -/
theorem isExtensionClosedVariety_coprime (p : ℕ) :
    IsExtensionClosedVariety (fun H : FiniteGrp.{u} ↦ p = 0 ∨ Nat.Coprime (Nat.card H) p) :=
  (isExtensionClosedVariety_finiteGroupClass (TauCeti.finiteGroupClassCoprime.{u} p)).of_iff
    fun H ↦ TauCeti.finiteGroupClassCoprime_mem_iff p H

/-- A topological group `G` is **prime-to-`p`** (pro-`p'`) if every quotient by an open normal
subgroup is a finite group of order coprime to `p` (or any finite group when `p = 0`). -/
def IsPrimeToP (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  TauCeti.IsProC (TauCeti.finiteGroupClassCoprime.{u} p) G

theorem isPrimeToP_def (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    IsPrimeToP p G = TauCeti.IsProC (TauCeti.finiteGroupClassCoprime.{u} p) G := rfl

/-- Open-normal quotient characterization of `IsPrimeToP`. -/
theorem isPrimeToP_iff {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] : IsPrimeToP p G ↔
    ∀ U : OpenNormalSubgroup G,
      Finite (G ⧸ U.toSubgroup) ∧ (p = 0 ∨ Nat.Coprime (Nat.card (G ⧸ U.toSubgroup)) p) := by
  rw [isPrimeToP_def, TauCeti.isProC_iff]
  exact forall_congr' fun U ↦ TauCeti.finiteGroupClassCoprime_memFinite_iff p (G ⧸ U.toSubgroup)

/-- Compatibility between `ProfiniteGrp.IsPrimeToP` and `ProfiniteGrp.IsProC`. -/
theorem isPrimeToP_iff_isProC (p : ℕ) (G : ProfiniteGrp.{u}) :
    IsPrimeToP p G ↔ IsProC (fun H : FiniteGrp.{u} ↦ p = 0 ∨ Nat.Coprime (Nat.card H) p) G := by
  rw [isPrimeToP_def, ← isProC_iff_tauCeti]; rfl

/-- For `p = 0`, every compact topological group is `IsPrimeToP 0`. -/
theorem isPrimeToP_zero_of_profinite (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : IsPrimeToP 0 G :=
  isPrimeToP_iff.mpr fun U ↦ ⟨Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen, Or.inl rfl⟩

/-- A finite group of order coprime to `p` (or any finite group when `p = 0`) is `IsPrimeToP p`
under any topology. -/
theorem IsPrimeToP.of_finite {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [Finite G]
    (h : p = 0 ∨ Nat.Coprime (Nat.card G) p) : IsPrimeToP p G :=
  isPrimeToP_iff.mpr fun U ↦ ⟨inferInstance, h.elim Or.inl fun hc ↦
    Or.inr (hc.coprime_dvd_left (Subgroup.card_quotient_dvd_card U.toSubgroup))⟩

/-- On a discrete group, `IsPrimeToP p` holds iff the group is finite of order coprime to `p`
(or finite when `p = 0`). -/
@[simp] theorem isPrimeToP_discrete_iff {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsPrimeToP p G ↔ Finite G ∧ (p = 0 ∨ Nat.Coprime (Nat.card G) p) := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, hcop⟩ ↦ IsPrimeToP.of_finite hcop⟩
  obtain ⟨_, hcop⟩ := (isPrimeToP_iff.mp hG) (⊥ : OpenNormalSubgroup G)
  let e : (G ⧸ (⊥ : OpenNormalSubgroup G).toSubgroup) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq OpenNormalSubgroup.toSubgroup_bot).trans
      QuotientGroup.quotientBot
  exact ⟨Finite.of_equiv _ e.toEquiv, by rwa [Nat.card_congr e.toEquiv] at hcop⟩

/-- A continuous surjective image of a prime-to-`p` group is prime-to-`p`. -/
theorem IsPrimeToP.of_surjective {p : ℕ} {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsPrimeToP p G) (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsPrimeToP p H :=
  TauCeti.IsProC.of_surjective
    (TauCeti.isProC_iff.mpr fun U ↦
      (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mpr ((isPrimeToP_iff.mp hG) U))
    f hf hsurj

/-- Any quotient of a prime-to-`p` group by a normal subgroup is prime-to-`p`. -/
theorem IsPrimeToP.quotient {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsPrimeToP p G) (N : Subgroup G) [N.Normal] : IsPrimeToP p (G ⧸ N) :=
  TauCeti.IsProC.quotient hG N

/-- `IsPrimeToP p` is invariant under continuous multiplicative equivalences. -/
theorem isPrimeToP_congr {p : ℕ} {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) : IsPrimeToP p G ↔ IsPrimeToP p H :=
  ⟨fun h ↦ h.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective,
   fun h ↦ h.of_surjective e.symm.toMulEquiv.toMonoidHom e.symm.continuous e.symm.surjective⟩

/-- Every subgroup of a profinite prime-to-`p` group is prime-to-`p` in the subspace topology. -/
theorem IsPrimeToP.subgroup {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsPrimeToP p G) (H : Subgroup G) : IsPrimeToP p H := isPrimeToP_iff.mpr fun V ↦ by
  obtain ⟨U, hUV⟩ := H.exists_openNormalSubgroup_comap_le V
  let f : H →* G ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).domRestrict H
  have hrange : (TauCeti.finiteGroupClassCoprime.{u} p).MemFinite f.range :=
    ((TauCeti.isProC_iff.mp hG) U).of_injective f.range.subtype Subtype.val_injective
  have hker : f.rangeRestrict.ker ≤ (QuotientGroup.mk' V.toSubgroup).ker := fun x hx ↦ by
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hx
    exact (QuotientGroup.eq_one_iff x).mpr (hUV ((QuotientGroup.eq_one_iff (x : G)).mp hx))
  let q' := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨_, hker⟩
  have hq' : Function.Surjective q' := fun z ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup z
    exact ⟨f.rangeRestrict x, by simp [q']⟩
  exact (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mp (hrange.of_surjective q' hq')

/-- Extension closure: an open continuous surjection onto a prime-to-`p` group with prime-to-`p`
kernel has prime-to-`p` total group. -/
theorem IsPrimeToP.of_ker_isPrimeToP {p : ℕ} {E : Type u} {G : Type v} [Group E]
    [TopologicalSpace E] [Group G] [TopologicalSpace G] (hG : IsPrimeToP p G) {f : E →* G}
    (hopen : IsOpenMap f) (hsurj : Function.Surjective f) (hker : IsPrimeToP p f.ker) :
    IsPrimeToP p E := isPrimeToP_iff.mpr fun U ↦ by
  let V : OpenNormalSubgroup G :=
    ⟨⟨U.toSubgroup.map f, hopen _ U.isOpen'⟩, U.isNormal'.map f hsurj⟩
  have : V.toSubgroup.Normal := V.isNormal'
  have hUV : U.toSubgroup ≤ V.toSubgroup.comap f := fun _ hx ↦ Subgroup.mem_map_of_mem f hx
  let q := QuotientGroup.map U.toSubgroup V.toSubgroup f hUV
  have hqsurj : Function.Surjective q := QuotientGroup.map_surjective_of_surjective _ _ f
    ((QuotientGroup.mk'_surjective V.toSubgroup).comp hsurj) hUV
  have hQmem : (TauCeti.finiteGroupClassCoprime.{u} p).MemFinite ((E ⧸ U.toSubgroup) ⧸ q.ker) :=
    (TauCeti.FiniteGroupClass.memFinite_congr
      (QuotientGroup.quotientKerEquivOfSurjective q hqsurj)).mpr
      ((TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mpr ((isPrimeToP_iff.mp hG) V))
  have hKmem : (TauCeti.finiteGroupClassCoprime.{u} p).MemFinite q.ker := by
    have hqker : q.ker = f.ker.map (QuotientGroup.mk' U.toSubgroup) := by
      simpa only [q, V, Subgroup.comap_map_eq, Subgroup.map_sup,
        QuotientGroup.map_mk'_self, bot_sup_eq] using
        QuotientGroup.ker_map U.toSubgroup V.toSubgroup f hUV
    let W := U.comap f.ker.subtype continuous_subtype_val
    let g : f.ker →* q.ker := ((QuotientGroup.mk' U.toSubgroup).comp f.ker.subtype).codRestrict
      q.ker fun x ↦ hqker ▸ Subgroup.mem_map_of_mem _ x.2
    have hgsurj : Function.Surjective g := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp (hqker ▸ hy); exact ⟨⟨x, hx⟩, rfl⟩
    have hWle : W.toSubgroup ≤ g.ker := fun x hx ↦
      Subtype.ext ((QuotientGroup.eq_one_iff (x : E)).mpr hx)
    have hWmem : (TauCeti.finiteGroupClassCoprime.{u} p).MemFinite (f.ker ⧸ W.toSubgroup) :=
      (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mpr ((isPrimeToP_iff.mp hker) W)
    exact hWmem.of_surjective (QuotientGroup.lift W.toSubgroup g hWle)
      (QuotientGroup.lift_surjective_of_surjective W.toSubgroup g hgsurj hWle)
  exact (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mp (hKmem.extension hQmem)

/-- Binary product of prime-to-`p` groups is prime-to-`p`. -/
theorem IsPrimeToP.prod {p : ℕ} {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsPrimeToP p G) (hH : IsPrimeToP p H) :
    IsPrimeToP p (G × H) := isPrimeToP_iff.mpr fun U ↦ by
  let V := OpenNormalSubgroup.comap U (ContinuousMonoidHom.inl G H).toMonoidHom
    (ContinuousMonoidHom.inl G H).continuous
  let W := OpenNormalSubgroup.comap U (ContinuousMonoidHom.inr G H).toMonoidHom
    (ContinuousMonoidHom.inr G H).continuous
  have hVW : V.toSubgroup.prod W.toSubgroup ≤ U.toSubgroup := Subgroup.prod_le_iff.mpr
    ⟨Subgroup.map_le_iff_le_comap.mpr fun _ hg ↦ by simpa [V] using hg,
     Subgroup.map_le_iff_le_comap.mpr fun _ hh ↦ by simpa [W] using hh⟩
  have hV : (TauCeti.finiteGroupClassCoprime.{u} p).MemFinite (G ⧸ V.toSubgroup) :=
    (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mpr ((isPrimeToP_iff.mp hG) V)
  have hW : (TauCeti.finiteGroupClassCoprime.{u} p).MemFinite (H ⧸ W.toSubgroup) :=
    (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mpr ((isPrimeToP_iff.mp hH) W)
  have hP := (TauCeti.FiniteGroupClass.memFinite_congr
    (QuotientGroup.prodMulEquiv V.toSubgroup W.toSubgroup).symm).mp (hV.prod hW)
  exact (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mp
    (hP.of_surjective (QuotientGroup.mapOfLE hVW) (QuotientGroup.mapOfLE_surjective hVW))

/-- Arbitrary product of prime-to-`p` groups is prime-to-`p`. -/
theorem IsPrimeToP.pi {p : ℕ} {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsPrimeToP p (G i)) :
    IsPrimeToP p (∀ i, G i) := by
  classical
  refine isPrimeToP_iff.mpr fun U ↦ ?_
  obtain ⟨I, s, hs, hsU⟩ := isOpen_pi_iff.mp U.toOpenSubgroup.isOpen 1 U.toSubgroup.one_mem
  let V i := OpenNormalSubgroup.comap U (MonoidHom.mulSingle G i) (continuous_mulSingle i)
  let f : (∀ i, G i) →* ∀ i : I, G i ⧸ (V i).toSubgroup :=
    MonoidHom.pi fun i ↦ (QuotientGroup.mk' (V i).toSubgroup).comp (Pi.evalMonoidHom G i)
  have hfU : f.ker ≤ U.toSubgroup := fun x hx ↦ by
    have hxV : ∀ i ∈ I, Pi.mulSingle i (x i) ∈ U.toSubgroup := fun i hi ↦
      OpenNormalSubgroup.mem_comap.mp ((QuotientGroup.eq_one_iff (x i)).mp
        (by simpa [f] using congrFun (MonoidHom.mem_ker.mp hx) ⟨i, hi⟩))
    have hsplit : x = (fun i ↦ if i ∈ I then x i else 1) * fun i ↦ if i ∈ I then 1 else x i := by
      funext i; by_cases hi : i ∈ I <;> simp [hi]
    rw [hsplit]
    exact mul_mem (Submonoid.pi_mem_of_mulSingle_mem_aux I _ (fun i hi ↦ by simp [hi])
        fun i hi ↦ by simpa [hi] using hxV i hi)
      (hsU fun i hi ↦ by simpa [Finset.mem_coe.mp hi] using (hs i (Finset.mem_coe.mp hi)).2)
  have hPi : (TauCeti.finiteGroupClassCoprime.{0} p).MemFinite (∀ i : I, G i ⧸ (V i).toSubgroup) :=
    TauCeti.FiniteGroupClass.MemFinite.pi fun i : I ↦
      (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mpr ((isPrimeToP_iff.mp (hG i.1)) (V i.1))
  exact (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mp
    ((hPi.of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)).of_surjective
      (QuotientGroup.mapOfLE hfU) (QuotientGroup.mapOfLE_surjective hfU))

/-! #### Maximal Prime-to-$p$ Quotient and Universal Property -/
section MaximalPrimeToP
variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]

/-- The **prime-to-`p` kernel** of `G`: the intersection of all open normal subgroups whose
quotient is a finite prime-to-`p` group. -/
def primeToPKernel : Subgroup G := TauCeti.proCKernel (TauCeti.finiteGroupClassCoprime.{u} p) G

theorem primeToPKernel_def :
    primeToPKernel p G = TauCeti.proCKernel (TauCeti.finiteGroupClassCoprime.{u} p) G := rfl

instance primeToPKernel_normal : (primeToPKernel p G).Normal :=
  TauCeti.proCKernel_normal (TauCeti.finiteGroupClassCoprime.{u} p) G

/-- The **maximal prime-to-`p` quotient** `G^{p'} = G ⧸ primeToPKernel p G`. -/
abbrev maximalPrimeToPQuotient : Type u :=
  TauCeti.proCCompletion (TauCeti.finiteGroupClassCoprime.{u} p) G

/-- The canonical quotient homomorphism `G →* G^{p'}`. -/
abbrev maximalPrimeToPQuotient.mk : G →* maximalPrimeToPQuotient p G :=
  TauCeti.proCCompletion.mk (TauCeti.finiteGroupClassCoprime.{u} p) G

@[simp] theorem maximalPrimeToPQuotient.mk_apply (x : G) :
    maximalPrimeToPQuotient.mk p G x = QuotientGroup.mk x := rfl

theorem maximalPrimeToPQuotient.mk_surjective :
    Function.Surjective (maximalPrimeToPQuotient.mk p G) := TauCeti.proCCompletion.mk_surjective _ G

@[continuity, fun_prop] theorem maximalPrimeToPQuotient.continuous_mk :
    Continuous (maximalPrimeToPQuotient.mk p G) := TauCeti.proCCompletion.continuous_mk _ G
end MaximalPrimeToP

section MaximalPrimeToPAPI
variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
theorem mem_primeToPKernel_iff {x : G} :
    x ∈ primeToPKernel p G ↔ ∀ U : OpenNormalSubgroup G, Finite (G ⧸ U.toSubgroup) →
      (p = 0 ∨ Nat.Coprime (Nat.card (G ⧸ U.toSubgroup)) p) → x ∈ U.toSubgroup := by
  rw [primeToPKernel_def, TauCeti.mem_proCKernel_iff]
  simp only [TauCeti.finiteGroupClassCoprime_memFinite_iff, and_imp]

instance isClosed_primeToPKernel [IsTopologicalGroup G] :
    IsClosed ((primeToPKernel p G : Subgroup G) : Set G) := TauCeti.isClosed_proCKernel

theorem isTopCharacteristic_primeToPKernel (p : ℕ) : IsTopCharacteristic G (primeToPKernel p G) :=
  isTopCharacteristic_iff_map_eq.mpr fun φ ↦
    TauCeti.map_proCKernel_eq (C := TauCeti.finiteGroupClassCoprime.{u} p) φ

theorem isPrimeToP_maximalPrimeToPQuotient [IsTopologicalGroup G] [CompactSpace G] :
    IsPrimeToP p (maximalPrimeToPQuotient p G) := TauCeti.isProC_proCCompletion

section Lift
variable {Q : Type v} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [TotallyDisconnectedSpace Q]

/-- Factorisation of a continuous homomorphism to a profinite prime-to-`p` group through
`maximalPrimeToPQuotient p G`. -/
def maximalPrimeToPQuotient.lift (hQ : IsPrimeToP p Q) (f : G →* Q) (hf : Continuous f) :
    maximalPrimeToPQuotient p G →* Q :=
  TauCeti.proCCompletion.lift (TauCeti.isProC_iff.mpr fun U ↦
    (TauCeti.finiteGroupClassCoprime_memFinite_iff p _).mpr ((isPrimeToP_iff.mp hQ) U)) f hf

theorem maximalPrimeToPQuotient.lift_mk (hQ : IsPrimeToP p Q) (f : G →* Q) (hf : Continuous f)
    (x : G) : maximalPrimeToPQuotient.lift hQ f hf (maximalPrimeToPQuotient.mk p G x) = f x :=
  TauCeti.proCCompletion.lift_mk _ f hf x

@[simp] theorem maximalPrimeToPQuotient.lift_comp_mk (hQ : IsPrimeToP p Q) (f : G →* Q)
    (hf : Continuous f) : (maximalPrimeToPQuotient.lift hQ f hf).comp
      (maximalPrimeToPQuotient.mk p G) = f := TauCeti.proCCompletion.lift_comp_mk _ f hf

@[continuity, fun_prop] theorem maximalPrimeToPQuotient.continuous_lift (hQ : IsPrimeToP p Q)
    (f : G →* Q) (hf : Continuous f) : Continuous (maximalPrimeToPQuotient.lift hQ f hf) :=
  TauCeti.proCCompletion.continuous_lift _ f hf

theorem maximalPrimeToPQuotient.lift_unique (hQ : IsPrimeToP p Q) (f : G →* Q) (hf : Continuous f)
    {g : maximalPrimeToPQuotient p G →* Q}
    (hg : ∀ x : G, g (maximalPrimeToPQuotient.mk p G x) = f x) :
    g = maximalPrimeToPQuotient.lift hQ f hf := TauCeti.proCCompletion.lift_unique _ f hf hg

/-- **Universal property of the maximal prime-to-`p` quotient.** -/
theorem existsUnique_lift_maximalPrimeToPQuotient (hQ : IsPrimeToP p Q) (f : G →* Q)
    (hf : Continuous f) :
    ∃! g : maximalPrimeToPQuotient p G →* Q,
      Continuous g ∧ ∀ x : G, g (maximalPrimeToPQuotient.mk p G x) = f x :=
  ⟨maximalPrimeToPQuotient.lift hQ f hf, ⟨maximalPrimeToPQuotient.continuous_lift hQ f hf,
    maximalPrimeToPQuotient.lift_mk hQ f hf⟩,
    fun _ hg ↦ maximalPrimeToPQuotient.lift_unique hQ f hf hg.2⟩
end Lift

section Map
variable {G' G'' : Type u} [Group G'] [TopologicalSpace G'] [Group G''] [TopologicalSpace G'']

/-- Functoriality of `maximalPrimeToPQuotient` on continuous homomorphisms. -/
def maximalPrimeToPQuotient.map (f : G →* G') (hf : Continuous f) :
    maximalPrimeToPQuotient p G →* maximalPrimeToPQuotient p G' :=
  TauCeti.proCCompletion.map (C := TauCeti.finiteGroupClassCoprime.{u} p) f hf

theorem maximalPrimeToPQuotient.map_mk (f : G →* G') (hf : Continuous f) (x : G) :
    maximalPrimeToPQuotient.map (p := p) f hf (maximalPrimeToPQuotient.mk p G x) =
      maximalPrimeToPQuotient.mk p G' (f x) := TauCeti.proCCompletion.map_mk f hf x

@[continuity, fun_prop] theorem maximalPrimeToPQuotient.continuous_map (f : G →* G')
    (hf : Continuous f) : Continuous (maximalPrimeToPQuotient.map (p := p) f hf) :=
  TauCeti.proCCompletion.continuous_map f hf

theorem maximalPrimeToPQuotient.map_surjective (f : G →* G') (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    Function.Surjective (maximalPrimeToPQuotient.map (p := p) f hf) := fun y ↦ by
  obtain ⟨x', rfl⟩ := maximalPrimeToPQuotient.mk_surjective p G' y
  obtain ⟨x, rfl⟩ := hsurj x'
  exact ⟨maximalPrimeToPQuotient.mk p G x, maximalPrimeToPQuotient.map_mk f hf x⟩

/-- Bundled continuous homomorphism `G^{p'} →ₜ* G'^{p'}` induced by `f : G →ₜ* G'`. -/
def maximalPrimeToPQuotient.continuousMap (f : G →ₜ* G') :
    maximalPrimeToPQuotient p G →ₜ* maximalPrimeToPQuotient p G' :=
  ⟨maximalPrimeToPQuotient.map (p := p) f.toMonoidHom f.continuous,
    maximalPrimeToPQuotient.continuous_map f.toMonoidHom f.continuous⟩

theorem maximalPrimeToPQuotient.continuousMap_mk (f : G →ₜ* G') (x : G) :
    maximalPrimeToPQuotient.continuousMap (p := p) f (maximalPrimeToPQuotient.mk p G x) =
      maximalPrimeToPQuotient.mk p G' (f x) :=
  maximalPrimeToPQuotient.map_mk f.toMonoidHom f.continuous x

@[simp] theorem maximalPrimeToPQuotient.continuousMap_id :
    maximalPrimeToPQuotient.continuousMap (p := p) (ContinuousMonoidHom.id G) =
      ContinuousMonoidHom.id (maximalPrimeToPQuotient p G) := by
  ext x; obtain ⟨g, rfl⟩ := maximalPrimeToPQuotient.mk_surjective p G x
  exact maximalPrimeToPQuotient.continuousMap_mk (ContinuousMonoidHom.id G) g

theorem maximalPrimeToPQuotient.continuousMap_comp (g : G' →ₜ* G'') (f : G →ₜ* G') :
    (maximalPrimeToPQuotient.continuousMap (p := p) g).comp
        (maximalPrimeToPQuotient.continuousMap (p := p) f) =
      maximalPrimeToPQuotient.continuousMap (p := p) (g.comp f) := by
  ext x; obtain ⟨a, rfl⟩ := maximalPrimeToPQuotient.mk_surjective p G x
  change maximalPrimeToPQuotient.continuousMap (p := p) g
      (maximalPrimeToPQuotient.continuousMap (p := p) f (maximalPrimeToPQuotient.mk p G a)) = _
  rw [maximalPrimeToPQuotient.continuousMap_mk, maximalPrimeToPQuotient.continuousMap_mk,
    maximalPrimeToPQuotient.continuousMap_mk]; rfl

/-- Continuous multiplicative equivalences induce equivalences of maximal prime-to-`p` quotients. -/
noncomputable def maximalPrimeToPQuotient.congr (e : G ≃ₜ* G') :
    maximalPrimeToPQuotient p G ≃ₜ* maximalPrimeToPQuotient p G' :=
  e.quotientCongr _ _ (TauCeti.map_proCKernel_eq (C := TauCeti.finiteGroupClassCoprime.{u} p) e)

theorem maximalPrimeToPQuotient.congr_mk (e : G ≃ₜ* G') (x : G) :
    maximalPrimeToPQuotient.congr (p := p) e (maximalPrimeToPQuotient.mk p G x) =
      maximalPrimeToPQuotient.mk p G' (e x) := e.quotientCongr_mk _ _ _ x
end Map

section Profinite
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
theorem primeToPKernel_eq_bot_iff : primeToPKernel p G = ⊥ ↔ IsPrimeToP p G :=
  TauCeti.proCKernel_eq_bot_iff

/-- Canonical equivalence `G^{p'} ≃ₜ* G` when `G` is already prime-to-`p`. -/
def maximalPrimeToPQuotient.equivOfIsPrimeToP (hG : IsPrimeToP p G) :
    maximalPrimeToPQuotient p G ≃ₜ* G := TauCeti.proCCompletion.equivOfIsProC hG

theorem maximalPrimeToPQuotient.equivOfIsPrimeToP_mk (hG : IsPrimeToP p G) (x : G) :
    maximalPrimeToPQuotient.equivOfIsPrimeToP hG (maximalPrimeToPQuotient.mk p G x) = x :=
  TauCeti.proCCompletion.equivOfIsProC_mk hG x

/-- Idempotence of the maximal prime-to-`p` quotient. -/
def maximalPrimeToPQuotient.idempotentEquiv :
    maximalPrimeToPQuotient p (maximalPrimeToPQuotient p G) ≃ₜ* maximalPrimeToPQuotient p G :=
  TauCeti.proCCompletion.idempotentEquiv

theorem maximalPrimeToPQuotient.idempotentEquiv_mk (x : maximalPrimeToPQuotient p G) :
    maximalPrimeToPQuotient.idempotentEquiv (maximalPrimeToPQuotient.mk p _ x) = x :=
  TauCeti.proCCompletion.idempotentEquiv_mk x
end Profinite
end MaximalPrimeToPAPI

/-! #### Interaction Between `IsProP` and `IsPrimeToP` -/

section SylowInteraction
variable {p : ℕ} [hp : Fact p.Prime]

/-- A profinite group that is simultaneously pro-`p` and prime-to-`p` for prime `p` is trivial. -/
theorem subsingleton_of_isProP_of_isPrimeToP {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hP : IsProP p G) (hP' : IsPrimeToP p G) : Subsingleton G := by
  refine subsingleton_of_forall_eq 1 fun x ↦
    Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
  have hUq := (isPrimeToP_iff.mp hP' U).2.resolve_left hp.out.ne_zero
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (isProP_iff.mp hP U)
  have h1 : Nat.card (G ⧸ U.toSubgroup) = 1 := by
    rw [hn] at hUq ⊢
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · exfalso; exact hp.out.not_dvd_one
        (Nat.dvd_gcd (dvd_pow_self p hn_pos.ne') dvd_rfl |>.trans (by rw [hUq]))
  have hsub : Subsingleton (G ⧸ U.toSubgroup) := (Nat.card_eq_one_iff_unique.mp h1).1
  exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)

section ExactSeq
variable {P : Type u} {Δ : Type v} {Γ : Type w}
  [Group P] [TopologicalSpace P] [CompactSpace P]
  [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [TotallyDisconnectedSpace Δ]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ]

/-- In a continuous short exact sequence `1 → P → Δ → Γ → 1` of profinite groups with `P` pro-`p`
and `Γ` prime-to-`p` (`p` prime), `range i` is the unique Sylow pro-`p` subgroup of `Δ` (every
pro-`p` subgroup of `Δ` is contained in `range i`). -/
theorem isProPSylow_unique_of_isPrimeToP_quotient {i : P →* Δ} {q : Δ →* Γ} (hi : Continuous i)
    (hq : Continuous q) (hqsurj : Function.Surjective q) (hexact : i.range = q.ker)
    (hP : IsProP p P) (hΓ : IsPrimeToP p Γ) :
    IsProPSylow p i.range ∧ ∀ Q : Subgroup Δ, IsProP p Q → Q ≤ i.range := by
  have hclosed : IsClosed (i.range : Set Δ) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range hi).isClosed
  have hP' : IsProP p i.range :=
    hP.of_surjective i.rangeRestrict (continuous_induced_rng.mpr hi) i.rangeRestrict_surjective
  have hSylow : IsProPSylow p i.range := isProPSylow_iff.mpr ⟨hclosed, hP', fun U ↦ by
    have hopen : IsOpenMap q :=
      (MonoidHom.isOpenQuotientMap_of_isQuotientMap
        (hq.isClosedMap.isQuotientMap hq hqsurj)).isOpenMap
    let V : OpenNormalSubgroup Γ :=
      ⟨⟨U.toSubgroup.map q, hopen _ U.isOpen'⟩, U.isNormal'.map q hqsurj⟩
    have : V.toSubgroup.Normal := V.isNormal'
    have hUV : U.toSubgroup ≤ V.toSubgroup.comap q := fun _ hx ↦ Subgroup.mem_map_of_mem q hx
    let φ := QuotientGroup.map U.toSubgroup V.toSubgroup q hUV
    have hφsurj : Function.Surjective φ := QuotientGroup.map_surjective_of_surjective _ _ q
      ((QuotientGroup.mk'_surjective V.toSubgroup).comp hqsurj) hUV
    have hker : φ.ker = i.range.map (QuotientGroup.mk' U.toSubgroup) := by
      rw [hexact]; simpa only [φ, V, Subgroup.comap_map_eq, Subgroup.map_sup,
        QuotientGroup.map_mk'_self, bot_sup_eq] using
        QuotientGroup.ker_map U.toSubgroup V.toSubgroup q hUV
    have hidx : (i.range.map (QuotientGroup.mk' U.toSubgroup)).index =
        Nat.card (Γ ⧸ V.toSubgroup) := by
      rw [← hker, Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφsurj).toEquiv
    rw [hidx]; have hcop := (isPrimeToP_iff.mp hΓ V).2.resolve_left hp.out.ne_zero
    exact fun hdvd ↦ hp.out.not_dvd_one (Nat.dvd_gcd hdvd dvd_rfl |>.trans (by rw [hcop]))⟩
  refine ⟨hSylow, fun Q hQ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hQ.exists_le_map_conj hSylow
  have hnorm : i.range.Normal := hexact ▸ q.normal_ker
  have hconj : i.range.map (MulAut.conj g).toMonoidHom = i.range := by
    ext x; refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hnorm.conj_mem y hy g, fun hx ↦
      ⟨g⁻¹ * x * g, hnorm.conj_mem' x hx g, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
  rwa [hconj] at hg

/-- In a continuous exact sequence `P → Δ → Γ` of profinite groups with `P` pro-`p`, `Γ`
prime-to-`p` (`p` prime), and `range i = ker q`, `range i` equals `primeToPKernel p Δ`. -/
theorem range_eq_primeToPKernel_of_exact [CompactSpace Γ] {i : P →* Δ} {q : Δ →* Γ}
    (hi : Continuous i) (hq : Continuous q) (hexact : i.range = q.ker)
    (hP : IsProP p P) (hΓ : IsPrimeToP p Γ) : i.range = primeToPKernel p Δ := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, rfl⟩
    let φ : P →* maximalPrimeToPQuotient p Δ := (maximalPrimeToPQuotient.mk p Δ).comp i
    have hφ : Continuous φ := (maximalPrimeToPQuotient.continuous_mk p Δ).comp hi
    have hclosed : IsClosed (φ.range : Set (maximalPrimeToPQuotient p Δ)) := by
      rw [MonoidHom.coe_range]; exact (isCompact_range hφ).isClosed
    have : CompactSpace φ.range := isCompact_iff_compactSpace.mp hclosed.isCompact
    have hrangeP : IsProP p φ.range :=
      hP.of_surjective φ.rangeRestrict (continuous_induced_rng.mpr hφ) φ.rangeRestrict_surjective
    have hsub : Subsingleton φ.range := subsingleton_of_isProP_of_isPrimeToP hrangeP
      ((isPrimeToP_maximalPrimeToPQuotient (p := p) (G := Δ)).subgroup φ.range)
    exact (QuotientGroup.eq_one_iff (i x)).mp (congrArg Subtype.val (hsub.elim ⟨φ x, ⟨x, rfl⟩⟩ 1))
  · rw [hexact, MonoidHom.mem_ker, ← maximalPrimeToPQuotient.lift_mk hΓ q hq x,
      show maximalPrimeToPQuotient.mk p Δ x = 1 from (QuotientGroup.eq_one_iff x).mpr hx, map_one]

/-- In a continuous short exact sequence `1 → P → Δ → Γ → 1` of profinite groups with `P` pro-`p`
and `Γ` prime-to-`p` (`p` prime), `maximalPrimeToPQuotient p Δ ≃ₜ* Γ`. -/
noncomputable def maximalPrimeToPQuotientEquivOfExact [CompactSpace Γ] {i : P →* Δ} {q : Δ →* Γ}
    (hi : Continuous i) (hq : Continuous q) (hqsurj : Function.Surjective q)
    (hexact : i.range = q.ker) (hP : IsProP p P) (hΓ : IsPrimeToP p Γ) :
    maximalPrimeToPQuotient p Δ ≃ₜ* Γ := by
  let f := maximalPrimeToPQuotient.lift hΓ q hq
  have hfcont : Continuous f := maximalPrimeToPQuotient.continuous_lift hΓ q hq
  have hfsurj : Function.Surjective f := fun y ↦
    let ⟨x, hx⟩ := hqsurj y
    ⟨maximalPrimeToPQuotient.mk p Δ x, (maximalPrimeToPQuotient.lift_mk hΓ q hq x).trans hx⟩
  have hfinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]; refine eq_bot_iff.mpr fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := maximalPrimeToPQuotient.mk_surjective p Δ z
    have hxq : x ∈ q.ker := by
      rw [MonoidHom.mem_ker] at hz ⊢; rwa [← maximalPrimeToPQuotient.lift_mk hΓ q hq x]
    rw [← hexact, range_eq_primeToPKernel_of_exact hi hq hexact hP hΓ] at hxq
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hxq)
  let e := MulEquiv.ofBijective f ⟨hfinj, hfsurj⟩
  exact ContinuousMulEquiv.mk e hfcont
    (hfcont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))

theorem maximalPrimeToPQuotientEquivOfExact_mk [CompactSpace Γ] {i : P →* Δ} {q : Δ →* Γ}
    (hi : Continuous i) (hq : Continuous q) (hqsurj : Function.Surjective q)
    (hexact : i.range = q.ker) (hP : IsProP p P) (hΓ : IsPrimeToP p Γ) (x : Δ) :
    maximalPrimeToPQuotientEquivOfExact hi hq hqsurj hexact hP hΓ
      (maximalPrimeToPQuotient.mk p Δ x) = q x := maximalPrimeToPQuotient.lift_mk hΓ q hq x
end ExactSeq
end SylowInteraction
end ProfiniteGrp

/-! ### 2. Maximal Prime-to-$p$ Quotient of $\widehat{\mathbb{Z}}$ -/
namespace TauCeti.zHat
open ProfiniteGrp

/-- For `p = 0`, the maximal prime-to-`0` quotient of `zHat` is `zHat` itself. -/
noncomputable def maximalPrimeToPQuotientEquivSelfZero :
    maximalPrimeToPQuotient 0 zHat.{u} ≃ₜ* zHat.{u} :=
  maximalPrimeToPQuotient.equivOfIsPrimeToP (isPrimeToP_zero_of_profinite zHat.{u})

theorem maximalPrimeToPQuotientEquivSelfZero_mk (x : zHat.{u}) :
    maximalPrimeToPQuotientEquivSelfZero (maximalPrimeToPQuotient.mk 0 zHat.{u} x) = x :=
  maximalPrimeToPQuotient.equivOfIsPrimeToP_mk _ x

/-- Every `ℓ`-adic integer group `Multiplicative ℤ_[ℓ]` with `ℓ ≠ p` is prime-to-`p`. -/
theorem isPrimeToP_multiplicative_padicInt_of_ne {p ℓ : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]
    (hne : ℓ ≠ p) : IsPrimeToP p (Multiplicative ℤ_[ℓ]) := isPrimeToP_iff.mpr fun U ↦ by
  refine ⟨Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen, Or.inr ?_⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isProP_iff.mp (isProP_multiplicative_padicInt ℓ) U)
  rw [hk]; exact ((Nat.coprime_primes hℓ.out hp.out).mpr hne).pow_left k

/-- The continuous projection from `zHat` onto `∏_{ℓ ≠ p} ℤ_[ℓ]` (written multiplicatively). -/
noncomputable def projPiPadicIntNe (p : ℕ) :
    zHat.{u} →ₜ* ∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p}, Multiplicative ℤ_[ℓ.1] where
  toFun x ℓ := Multiplicative.ofAdd (component ℓ.1 (Additive.ofMul x))
  map_one' := funext fun _ ↦ by simp
  map_mul' _ _ := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun ℓ ↦
    continuous_ofAdd.comp ((continuous_component ℓ.1).comp continuous_ofMul)

@[simp] theorem projPiPadicIntNe_apply (p : ℕ) (x : zHat.{u})
    (ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p}) :
    projPiPadicIntNe p x ℓ = Multiplicative.ofAdd (component ℓ.1 (Additive.ofMul x)) := rfl

/-- **Maximal prime-to-`p` quotient of `ℤ̂`.** For a prime `p`, the maximal prime-to-`p` quotient
of `zHat` is canonically topologically isomorphic to `∏_{ℓ ≠ p} ℤ_ℓ`. -/
noncomputable def maximalPrimeToPQuotientEquivPiPadicInt (p : ℕ) [hp : Fact p.Prime] :
    maximalPrimeToPQuotient p zHat.{u} ≃ₜ*
      ∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p}, Multiplicative ℤ_[ℓ.1] := by
  classical
  let ι : Multiplicative ℤ_[p] →* zHat.{u} :=
    (ringEquivPiPadicInt.{u}.symm.toAddMonoidHom.comp
      (AddMonoidHom.single (fun q : Nat.Primes ↦ ℤ_[q]) ⟨p, hp.out⟩)).toMultiplicativeLeft
  have hι_apply (t : ℤ_[p]) :
      ι (Multiplicative.ofAdd t) =
        (ringEquivPiPadicInt.{u}.symm (Pi.single (⟨p, hp.out⟩ : Nat.Primes) t)).toMul := rfl
  have hιcont : Continuous ι := (continuous_toMul.comp (continuous_ringEquivPiPadicInt_symm.{u}.comp
    ((continuous_single (A := fun q : Nat.Primes ↦ ℤ_[q]) ⟨p, hp.out⟩).comp
      continuous_toAdd))).congr fun _ ↦ rfl
  let q := projPiPadicIntNe.{u} p
  have hqsurj : Function.Surjective q := fun f ↦ by
    let g : ∀ ℓ : Nat.Primes, ℤ_[ℓ] := fun ℓ ↦ if h : (ℓ : ℕ) ≠ p then (f ⟨ℓ, h⟩).toAdd else 0
    refine ⟨(ringEquivPiPadicInt.{u}.symm g).toMul, funext fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
    simp only [q, projPiPadicIntNe_apply, ofMul_toMul, component_ringEquivPiPadicInt_symm, g]
    rw [dite_eq_left_of_eq_true (eq_true hℓ), ofAdd_toAdd]
  have hexact : ι.range = q.toMonoidHom.ker := by
    ext x; refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨t, rfl⟩; rw [MonoidHom.mem_ker]; funext ⟨ℓ, hℓ⟩
      have hne : ℓ ≠ ⟨p, hp.out⟩ := fun heq ↦ hℓ (congrArg Subtype.val heq)
      have hιt : ι t =
          (ringEquivPiPadicInt.{u}.symm (Pi.single (⟨p, hp.out⟩ : Nat.Primes) t.toAdd)).toMul := by
        simpa only [ofAdd_toAdd] using hι_apply t.toAdd
      change Multiplicative.ofAdd (component ℓ (Additive.ofMul (ι t))) = 1
      rw [hιt, ofMul_toMul, component_ringEquivPiPadicInt_symm, Pi.single_eq_of_ne hne, ofAdd_zero]
    · rw [MonoidHom.mem_ker] at hx
      refine ⟨Multiplicative.ofAdd (component p (Additive.ofMul x)),
        Additive.ofMul.injective (ringEquivPiPadicInt.{u}.injective (funext fun ℓ ↦ ?_))⟩
      rw [hι_apply, ofMul_toMul, ringEquivPiPadicInt_apply, ringEquivPiPadicInt_apply,
        component_ringEquivPiPadicInt_symm]
      by_cases hℓ : (ℓ : ℕ) = p
      · have hℓ' : ℓ = ⟨p, hp.out⟩ := Subtype.ext hℓ; subst hℓ'
        exact Pi.single_eq_same (M := fun q : Nat.Primes ↦ ℤ_[q]) ⟨p, hp.out⟩ _
      · have hne : ℓ ≠ (⟨p, hp.out⟩ : Nat.Primes) := fun heq ↦ hℓ (congrArg Subtype.val heq)
        rw [Pi.single_eq_of_ne hne]
        exact (congrArg Multiplicative.toAdd (congrFun hx ⟨ℓ, hℓ⟩)).symm
  exact maximalPrimeToPQuotientEquivOfExact (i := ι) (q := q.toMonoidHom)
    hιcont q.continuous hqsurj hexact (isProP_multiplicative_padicInt p)
    (IsPrimeToP.pi fun ℓ ↦ isPrimeToP_multiplicative_padicInt_of_ne ℓ.2)

theorem maximalPrimeToPQuotientEquivPiPadicInt_mk (p : ℕ) [Fact p.Prime] (x : zHat.{u})
    (ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ p}) :
    maximalPrimeToPQuotientEquivPiPadicInt p (maximalPrimeToPQuotient.mk p zHat.{u} x) ℓ =
      Multiplicative.ofAdd (component ℓ.1 (Additive.ofMul x)) := by
  dsimp only [maximalPrimeToPQuotientEquivPiPadicInt]
  exact congrFun (maximalPrimeToPQuotientEquivOfExact_mk (P := Multiplicative ℤ_[p])
    _ _ _ _ _ _ x) ℓ

/-- The maximal prime-to-`p` quotient of `ℤ̂` is nontrivial for every prime `p`. -/
theorem nontrivial_maximalPrimeToPQuotient (p : ℕ) [Fact p.Prime] :
    Nontrivial (maximalPrimeToPQuotient p zHat.{u}) := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (p + 1)
  have hne : q ≠ p := by omega
  have : Fact q.Prime := ⟨hq_prime⟩
  refine ⟨⟨1, maximalPrimeToPQuotient.mk p zHat.{u} gen, fun h ↦ ?_⟩⟩
  have hev := congrFun (congrArg (maximalPrimeToPQuotientEquivPiPadicInt p) h) ⟨⟨q, hq_prime⟩, hne⟩
  simp only [map_one, Pi.one_apply, maximalPrimeToPQuotientEquivPiPadicInt_mk] at hev
  rw [show component q (Additive.ofMul (gen : zHat.{u})) = 1 by
    rw [component_apply, toMul_ofMul, lift_gen, toAdd_ofAdd]] at hev
  exact zero_ne_one (congrArg Multiplicative.toAdd hev)

/-- The maximal prime-to-`p` quotient of `ℤ̂` is pro-cyclic, topologically generated by the image
of `zHat.gen`. -/
theorem topologicallyGenerates_maximalPrimeToPQuotient_gen (p : ℕ) :
    (Subgroup.closure ({maximalPrimeToPQuotient.mk p zHat.{u} gen} : Set _)).topologicalClosure =
      ⊤ := by
  have hgenZ : (Subgroup.closure ({(gen : zHat.{u})} : Set zHat.{u})).topologicalClosure = ⊤ :=
    top_unique fun x _ ↦ closure_mono (by
      rintro _ ⟨z, rfl⟩
      exact Subgroup.mem_closure_singleton.mpr ⟨z.toAdd, by rw [← ofInt_ofAdd, ofAdd_toAdd]⟩)
      (denseRange_ofInt.closure_eq ▸ Set.mem_univ x)
  simpa only [Set.image_singleton] using topologicalClosure_closure_image_eq_top hgenZ
    (maximalPrimeToPQuotient.continuous_mk p zHat.{u})
    (maximalPrimeToPQuotient.mk_surjective p zHat.{u}).denseRange
end TauCeti.zHat

/-! ### 3. Characteristic Pro-$p$ Pushouts, Maschke Splitting, and Equivariant Retraction -/
namespace ProfiniteGrp
/-! #### 3.1 Characteristic Pro-$p$ Pushout Extensions -/
section CharProPPushout
variable (p : ℕ) {Δt : Type u} {Γ : Type v} [Group Δt] [TopologicalSpace Δt] [Group Γ]

/-- The closed normal subgroup `K' = (proPKernel p (ker q)).map (ker q).subtype` of `Δt` obtained
from the topologically characteristic pro-`p` kernel of `ker q`. -/
def charProPKernel (q : Δt →* Γ) : Subgroup Δt := (TauCeti.proPKernel p q.ker).map q.ker.subtype

theorem charProPKernel_def (q : Δt →* Γ) :
    charProPKernel p q = (TauCeti.proPKernel p q.ker).map q.ker.subtype := rfl

instance charProPKernel_normal [IsTopologicalGroup Δt] (q : Δt →* Γ) :
    (charProPKernel p q).Normal :=
  (TauCeti.isTopCharacteristic_proPKernel (G := q.ker) p).map_subtype_normal

theorem charProPKernel_le_ker (q : Δt →* Γ) : charProPKernel p q ≤ q.ker :=
  Subgroup.map_subtype_le _

theorem isClosed_charProPKernel [IsTopologicalGroup Δt] [TopologicalSpace Γ] [T2Space Γ]
    {q : Δt →* Γ} (hq : Continuous q) :
    IsClosed ((charProPKernel p q : Subgroup Δt) : Set Δt) :=
  (by rw [charProPKernel_def, Subgroup.coe_map] :
    ((charProPKernel p q : Subgroup Δt) : Set Δt) = _).symm ▸
    (isClosed_singleton.preimage hq).isClosedMap_subtype_val _
      (TauCeti.isClosed_proPKernel (p := p) (G := q.ker))

/-- The **characteristic pro-`p` pushout** `Δt ⧸ charProPKernel p q`, sitting in a short exact
sequence `1 → (ker q)^{(p)} → Δt ⧸ K' → Γ → 1`. -/
abbrev charProPPushout (q : Δt →* Γ) : Type u := Δt ⧸ charProPKernel p q

/-- Canonical quotient map `Δt →* charProPPushout p q`. -/
abbrev charProPPushout.mk [IsTopologicalGroup Δt] (q : Δt →* Γ) :
    Δt →* charProPPushout p q := QuotientGroup.mk' (charProPKernel p q)

@[simp] theorem charProPPushout.mk_apply [IsTopologicalGroup Δt] (q : Δt →* Γ) (x : Δt) :
    charProPPushout.mk p q x = QuotientGroup.mk x := rfl

/-- Canonical projection `charProPPushout p q →* Γ`. -/
def charProPPushout.proj [IsTopologicalGroup Δt] (q : Δt →* Γ) : charProPPushout p q →* Γ :=
  QuotientGroup.lift (charProPKernel p q) q (charProPKernel_le_ker p q)

theorem charProPPushout.proj_mk [IsTopologicalGroup Δt] (q : Δt →* Γ) (x : Δt) :
    charProPPushout.proj p q (charProPPushout.mk p q x) = q x := rfl

@[continuity, fun_prop] theorem charProPPushout.continuous_proj [IsTopologicalGroup Δt]
    [TopologicalSpace Γ] {q : Δt →* Γ} (hq : Continuous q) :
    Continuous (charProPPushout.proj p q) :=
  (QuotientGroup.isQuotientMap_mk (charProPKernel p q)).continuous_iff.mpr hq

theorem charProPPushout.proj_surjective [IsTopologicalGroup Δt] {q : Δt →* Γ}
    (hq : Function.Surjective q) : Function.Surjective (charProPPushout.proj p q) :=
  QuotientGroup.lift_surjective_of_surjective _ _ hq _

/-- The kernel of `charProPPushout.proj p q` is topologically isomorphic to the maximal pro-`p`
quotient `(ker q)^{(p)}`. -/
noncomputable def charProPPushout.kerEquivMaximalProPQuotient [IsTopologicalGroup Δt]
    [CompactSpace Δt] [TopologicalSpace Γ] [T2Space Γ] {q : Δt →* Γ} (hq : Continuous q) :
    (charProPPushout.proj p q).ker ≃ₜ* TauCeti.maximalProPQuotient p q.ker := by
  have : CompactSpace q.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hq).isCompact
  have : IsClosed ((charProPKernel p q : Subgroup Δt) : Set Δt) := isClosed_charProPKernel p hq
  let ψ : q.ker →* (charProPPushout.proj p q).ker :=
    ((charProPPushout.mk p q).comp q.ker.subtype).codRestrict _ fun x ↦ x.2
  have hψK : TauCeti.proPKernel p q.ker ≤ ψ.ker := fun k hk ↦
    Subtype.ext ((QuotientGroup.eq_one_iff (k : Δt)).mpr ⟨k, hk, rfl⟩)
  let φ := QuotientGroup.lift (TauCeti.proPKernel p q.ker) ψ hψK
  have hφcont : Continuous φ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  have hφsurj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨QuotientGroup.mk ⟨x, hy⟩, rfl⟩
  have hφinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine eq_bot_iff.mpr fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨k, hk, hkx⟩ := (QuotientGroup.eq_one_iff (x : Δt)).mp (congrArg Subtype.val hz)
    have : x = k := Subtype.ext hkx.symm
    subst this; exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hk)
  let e := MulEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  exact (ContinuousMulEquiv.mk e hφcont
    (hφcont.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv))).symm

/-- The kernel of `charProPPushout.proj p q` is pro-`p`. -/
theorem charProPPushout.isProP_ker [IsTopologicalGroup Δt] [CompactSpace Δt]
    [TopologicalSpace Γ] [T2Space Γ] {q : Δt →* Γ} (hq : Continuous q) :
    IsProP p (charProPPushout.proj p q).ker := by
  have : CompactSpace q.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hq).isCompact
  exact (isProP_congr (charProPPushout.kerEquivMaximalProPQuotient p hq)).mpr
    TauCeti.isProP_maximalProPQuotient

section Factor
variable [IsTopologicalGroup Δt] [TopologicalSpace Γ] [T2Space Γ]
  {Δ : Type w} [Group Δ] [TopologicalSpace Δ]
  [IsTopologicalGroup Δ] [CompactSpace Δ] [TotallyDisconnectedSpace Δ]
  {q : Δt →* Γ} {qΔ : Δ →* Γ} (hqΔ : Continuous qΔ) (π : Δt →* Δ) (hπ : Continuous π)
  (hcomm : qΔ.comp π = q) (hkerP : IsProP p qΔ.ker)

/-- Given a continuous homomorphism `π : Δt →* Δ` over `Γ` (`qΔ ∘ π = q`) whose target kernel
`qΔ.ker` is profinite and pro-`p`, `π` factors continuously through `charProPPushout p q`
commuting with the projections to `Γ`. -/
def charProPPushout.factor : charProPPushout p q →* Δ := by
  refine QuotientGroup.lift (charProPKernel p q) π ?_
  rintro _ ⟨k, hk, rfl⟩
  let r : q.ker →* qΔ.ker := (π.comp q.ker.subtype).codRestrict qΔ.ker fun x ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.comp_apply,
      hcomm]; exact x.2
  have : CompactSpace qΔ.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hqΔ).isCompact
  exact congrArg Subtype.val
    (TauCeti.proPKernel_le_ker hkerP r ((hπ.comp continuous_subtype_val).subtype_mk _) hk)

theorem charProPPushout.factor_mk (x : Δt) :
    charProPPushout.factor p hqΔ π hπ hcomm hkerP (charProPPushout.mk p q x) = π x := rfl

@[continuity, fun_prop] theorem charProPPushout.continuous_factor :
    Continuous (charProPPushout.factor p hqΔ π hπ hcomm hkerP) :=
  (QuotientGroup.isQuotientMap_mk (charProPKernel p q)).continuous_iff.mpr hπ

@[simp] theorem charProPPushout.proj_comp_factor :
    qΔ.comp (charProPPushout.factor p hqΔ π hπ hcomm hkerP) = charProPPushout.proj p q := by
  ext x; exact DFunLike.congr_fun hcomm x
end Factor
end CharProPPushout

/-! #### 3.2 Maschke's Theorem for $\mathbb{F}_p[\Gamma]$-Modules -/
section MaschkeFp
variable {p : ℕ} [hp : Fact p.Prime]

/-- If `Nat.Coprime (Nat.card Γ) p`, then `(Nat.card Γ : ZMod p) ≠ 0`. -/
theorem neZero_natCard_zmod_of_coprime {Γ : Type*} (hcop : Nat.Coprime (Nat.card Γ) p) :
    NeZero (Nat.card Γ : ZMod p) :=
  ⟨fun h ↦ hp.out.not_dvd_one
    (Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff (Nat.card Γ) p).mp h) dvd_rfl |>.trans (by rw [hcop]))⟩

private def actionLinearMap {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module (ZMod p) V]
    [DistribMulAction Γ V] [SMulCommClass (ZMod p) Γ V] (g : Γ) : V →ₗ[ZMod p] V where
  toFun v := g • v
  map_add' := smul_add g
  map_smul' c v := (smul_comm c g v).symm

section Splitting
variable {Γ : Type*} [Group Γ] [Finite Γ] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
  [DistribMulAction Γ V] [DistribMulAction Γ W]
  [SMulCommClass (ZMod p) Γ V] [SMulCommClass (ZMod p) Γ W]

/-- **Maschke's theorem for `𝔽_p[Γ]`-modules (injection splitting).**
For a prime `p` and a finite group `Γ` of order coprime to `p`, every `Γ`-equivariant injective
`𝔽_p`-linear map has a `Γ`-equivariant `𝔽_p`-linear left inverse by averaging over `Γ`. -/
theorem exists_equivariant_leftInverse_zmod (hcop : Nat.Coprime (Nat.card Γ) p)
    (f : V →ₗ[ZMod p] W) (hf_eq : ∀ (g : Γ) (v : V), f (g • v) = g • f v)
    (hfinj : Function.Injective f) : ∃ r : W →ₗ[ZMod p] V,
      (∀ (g : Γ) (w : W), r (g • w) = g • r w) ∧ r.comp f = LinearMap.id := by
  classical
  have _ : Fintype Γ := Fintype.ofFinite Γ
  have hinv : (Nat.card Γ : ZMod p)⁻¹ * (Nat.card Γ : ZMod p) = 1 :=
    inv_mul_cancel₀ (neZero_natCard_zmod_of_coprime (Γ := Γ) hcop).out
  let r₀ : W →ₗ[ZMod p] V := f.leftInverse
  have hr₀ : ∀ v : V, r₀ (f v) = v := f.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hfinj)
  let avg : W →ₗ[ZMod p] V :=
    (Nat.card Γ : ZMod p)⁻¹ • ∑ g : Γ, (actionLinearMap g⁻¹) ∘ₗ r₀ ∘ₗ (actionLinearMap g)
  refine ⟨avg, fun g w ↦ ?_, LinearMap.ext fun v ↦ ?_⟩
  · simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      actionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← smul_comm (Nat.card Γ : ZMod p)⁻¹ g]; congr 1; rw [Finset.smul_sum]
    refine Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _ fun h ↦ ?_
    simp only [mul_inv_rev, mul_smul, smul_inv_smul]
  · simp only [avg, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      actionLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    have hterm (g : Γ) : g⁻¹ • r₀ (g • f v) = v := by rw [← hf_eq g v, hr₀, inv_smul_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p),
      Fintype.card_eq_nat_card, smul_smul, hinv, one_smul]

/-- **Maschke's theorem for `𝔽_p[Γ]`-modules (surjection splitting).**
For a prime `p` and a finite group `Γ` of order coprime to `p`, every `Γ`-equivariant surjective
`𝔽_p`-linear map has a `Γ`-equivariant `𝔽_p`-linear right inverse (section) constructed by
averaging `|Γ|⁻¹ ∑_{g ∈ Γ} g • s₀(g⁻¹ • w)`. -/
theorem exists_equivariant_rightInverse_zmod (hcop : Nat.Coprime (Nat.card Γ) p)
    (f : V →ₗ[ZMod p] W) (hf_eq : ∀ (g : Γ) (v : V), f (g • v) = g • f v)
    (hfsurj : Function.Surjective f) :
    ∃ s : W →ₗ[ZMod p] V,
      (∀ (g : Γ) (w : W), s (g • w) = g • s w) ∧ f.comp s = LinearMap.id := by
  classical
  have _ : Fintype Γ := Fintype.ofFinite Γ
  have hinv : (Nat.card Γ : ZMod p)⁻¹ * (Nat.card Γ : ZMod p) = 1 :=
    inv_mul_cancel₀ (neZero_natCard_zmod_of_coprime (Γ := Γ) hcop).out
  obtain ⟨s₀, hs₀⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hfsurj)
  let avg : W →ₗ[ZMod p] V :=
    (Nat.card Γ : ZMod p)⁻¹ • ∑ g : Γ, (actionLinearMap g) ∘ₗ s₀ ∘ₗ (actionLinearMap g⁻¹)
  refine ⟨avg, fun g w ↦ ?_, LinearMap.ext fun w ↦ ?_⟩
  · simp only [avg, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      actionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← smul_comm (Nat.card Γ : ZMod p)⁻¹ g]; congr 1; rw [Finset.smul_sum]
    refine Fintype.sum_bijective (g⁻¹ * ·) (Group.mulLeft_bijective g⁻¹) _ _ fun h ↦ ?_
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  · simp only [avg, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      actionLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, map_smul, map_sum]
    have hterm (g : Γ) : f (g • s₀ (g⁻¹ • w)) = w := by
      rw [hf_eq g, show f (s₀ (g⁻¹ • w)) = g⁻¹ • w from LinearMap.congr_fun hs₀ (g⁻¹ • w),
        smul_inv_smul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p),
      Fintype.card_eq_nat_card, smul_smul, hinv, one_smul]
end Splitting
end MaschkeFp

/-! #### 3.3 Profinite Inverse-Limit Retraction, Pro-$p$ Direct Factors, and Equivariant Lifting -/
section EquivariantRetraction

/-- **Profinite retraction from cofinal compatible finite-quotient retracts**:
given a continuous homomorphism `τ : Δ →ₜ* Δt` between profinite groups and a cofinal family
`N : ι → OpenNormalSubgroup Δ` admitting compatible continuous homomorphisms
`ψ i : Δt →ₜ* Δ ⧸ N i` with `ψ i ∘ τ = mk`, there is a continuous homomorphism `s : Δt →ₜ* Δ`
with `s.comp τ = id` (making `Δ` a semidirect factor of `Δt`). -/
theorem exists_continuous_retract_of_cofinal_quotients {Δ : Type u} {Δt : Type v}
    [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
    [TotallyDisconnectedSpace Δ] [Group Δt] [TopologicalSpace Δt]
    (τ : Δ →ₜ* Δt) {ι : Type*} {N : ι → OpenNormalSubgroup Δ}
    (hcof : ∀ U : OpenNormalSubgroup Δ, ∃ i, N i ≤ U)
    (ψ : ∀ i, Δt →ₜ* Δ ⧸ (N i).toSubgroup)
    (hcompat : ∀ ⦃i j : ι⦄ (hle : N i ≤ N j),
      (QuotientGroup.mapOfLE hle).comp (ψ i).toMonoidHom = (ψ j).toMonoidHom)
    (hretract : ∀ i, (ψ i).toMonoidHom.comp τ.toMonoidHom = QuotientGroup.mk' (N i).toSubgroup) :
    ∃ s : Δt →ₜ* Δ, s.comp τ = ContinuousMonoidHom.id Δ ∧
      ∀ i, (QuotientGroup.mk' (N i).toSubgroup).comp s.toMonoidHom = (ψ i).toMonoidHom := by
  obtain ⟨s, hs, -⟩ := existsUnique_monoidHom_mk'_comp_eq_of_forall_exists_le hcof
    (fun i ↦ (ψ i).toMonoidHom) hcompat
  have hscont : Continuous s := continuous_iff_forall_continuous_mk.mpr fun U ↦ by
    obtain ⟨i, hi⟩ := hcof U
    have hcomp : (fun x ↦ (s x : Δ ⧸ U.toSubgroup)) = (QuotientGroup.mapOfLE hi) ∘ (ψ i) :=
      funext fun x ↦ ((QuotientGroup.mapOfLE_mk hi (s x)).symm).trans
        (congrArg _ (DFunLike.congr_fun (hs i) x))
    rw [hcomp]; exact continuous_of_discreteTopology.comp (ψ i).continuous
  refine ⟨⟨s, hscont⟩, ContinuousMonoidHom.ext fun x ↦ eq_of_forall_mk_eq fun U ↦ ?_, hs⟩
  obtain ⟨i, hi⟩ := hcof U
  simpa using congrArg (QuotientGroup.mapOfLE hi)
    ((DFunLike.congr_fun (hs i) (τ x)).trans (DFunLike.congr_fun (hretract i) x))

/-! ##### Helper 1: Pontryagin Duality Retraction on Frattini Quotients -/
private theorem exists_frattiniRetract_of_dualSection {p : ℕ} [Fact p.Prime] {P F : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [Group F]
    [TopologicalSpace F] (ι : P →ₜ* F)
    (σ : continuousZModDual p P →ₗ[ZMod p] continuousZModDual p F)
    (hσ : (ι.continuousZModDualMap (n := p)).comp σ = LinearMap.id) :
    ∃ rbar : F →ₜ* P ⧸ proPFrattini p P,
      rbar.comp ι = Subgroup.quotientMkContinuousMonoidHom (proPFrattini p P) ∧
      ∀ (y : F) (χ : continuousZModDual p P),
        ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ).toMul (rbar y) =
          (σ χ).toMul y := by
  classical
  let Φ := proPFrattini p P; let V := continuousZModDual p P
  let ev : (P ⧸ Φ) →ₜ* (V → Multiplicative (ZMod p)) :=
    { toFun := fun z χ ↦ ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ).toMul z,
      map_one' := funext fun _ ↦ map_one _, map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _,
      continuous_toFun := continuous_pi fun χ ↦
        ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ).toMul.continuous }
  have hev_inj : Function.Injective ev := by
    change Function.Injective ev.toMonoidHom; rw [← MonoidHom.ker_eq_bot_iff]
    refine eq_bot_iff.mpr fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    refine Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr ?_)
    dsimp only [Φ]; rw [proPFrattini_eq_iInf_ker, Subgroup.mem_iInf]; intro χ
    have h1 : ((frattiniQuotientDualEquiv (p := p) (G := P)).symm (Additive.ofMul χ)).toMul
        (x : P ⧸ proPFrattini p P) = 1 := congrFun hz (Additive.ofMul χ)
    rwa [frattiniQuotientDualEquiv_symm_apply_mk, toMul_ofMul] at h1
  have hev_closed : Topology.IsClosedEmbedding ev := ev.continuous.isClosedEmbedding hev_inj
  have hev_range (φ : V → Multiplicative (ZMod p))
      (hφ : ∀ χ₁ χ₂ : V, φ (χ₁ + χ₂) = φ χ₁ * φ χ₂) : φ ∈ Set.range ev := by
    rw [← hev_closed.isClosed_range.closure_eq, mem_closure_iff_nhds]; intro U hU
    rw [nhds_pi, Filter.mem_pi] at hU; obtain ⟨I, hIfin, t, ht, htU⟩ := hU
    let L : V →ₗ[ZMod p] ZMod p := AddMonoidHom.toZModLinearMap p
      { toFun := fun χ ↦ Multiplicative.toAdd (φ χ),
        map_zero' := by
          have h0 := hφ 0 0; rw [add_zero] at h0
          simpa using mul_left_cancel (a := φ 0) (by simpa using h0.symm),
        map_add' := fun χ₁ χ₂ ↦ by simp [hφ χ₁ χ₂] }
    let S : Submodule (ZMod p) V := Submodule.span (ZMod p) I
    have _ : Module.Finite (ZMod p) S := Module.Finite.span_of_finite (ZMod p) hIfin
    let evS : Additive (P ⧸ Φ) →ₗ[ZMod p] Module.Dual (ZMod p) S := AddMonoidHom.toZModLinearMap p
      { toFun := fun z ↦
          { toFun := fun χ ↦ Multiplicative.toAdd (ev z.toMul χ.1),
            map_add' := fun χ₁ χ₂ ↦ by
              simpa [ev, continuousZModDual.evalₗ_apply, ← map_add] using
                map_add (continuousZModDual.evalₗ z.toMul)
                  ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ₁.1)
                  ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ₂.1),
            map_smul' := fun c χ ↦ by
              simpa [ev, continuousZModDual.evalₗ_apply, ← map_smul] using
                map_smul (continuousZModDual.evalₗ z.toMul) c
                  ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ.1) },
        map_zero' := LinearMap.ext fun _ ↦ by simp [ev],
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [ev, toMul_add] }
    have hevS_surj : Function.Surjective evS := by
      rw [← LinearMap.range_eq_top]; by_contra hlt
      obtain ⟨α, hα0, hαker⟩ :=
        (LinearMap.range evS).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hlt)
      let χ : S := (Module.evalEquiv (ZMod p) S).symm α
      have hχ0 : χ ≠ 0 := fun h0 ↦
        hα0 ((Module.evalEquiv (ZMod p) S).symm.injective (by simpa [χ] using h0))
      have hχ_van (z : P ⧸ Φ) :
          ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ.1).toMul z = 1 := by
        have h1 : α (evS (Additive.ofMul z)) = 0 := hαker ⟨Additive.ofMul z, rfl⟩
        have h2 : evS (Additive.ofMul z) χ = α (evS (Additive.ofMul z)) :=
          Module.apply_evalEquiv_symm_apply (ZMod p) S (evS (Additive.ofMul z)) α
        exact Multiplicative.toAdd.injective (by simpa [ev, evS] using h2.trans h1)
      have hχ1 : χ.1 = 0 := (frattiniQuotientDualEquiv (p := p) (G := P)).symm.injective (by
        rw [map_zero]; exact Additive.toMul.injective (ContinuousMonoidHom.ext hχ_van))
      exact hχ0 (Subtype.ext hχ1)
    obtain ⟨z, hz⟩ := hevS_surj (L.comp S.subtype)
    refine ⟨ev z.toMul, htU fun χ hχI ↦ ?_, ⟨z.toMul, rfl⟩⟩
    have hval : ev z.toMul χ = φ χ := Multiplicative.toAdd.injective (by
      simpa [evS, L] using LinearMap.congr_fun hz ⟨χ, Submodule.subset_span hχI⟩)
    rw [hval]; exact mem_of_mem_nhds (ht χ)
  let ψ : F →ₜ* (V → Multiplicative (ZMod p)) :=
    { toFun := fun y χ ↦ (σ χ).toMul y, map_one' := funext fun _ ↦ map_one _,
      map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _,
      continuous_toFun := continuous_pi fun χ ↦ (σ χ).toMul.continuous }
  have hψ_mem (y : F) : ψ y ∈ Set.range ev :=
    hev_range (ψ y) fun _ _ ↦ by simp [ψ, map_add, toMul_add, ContinuousMonoidHom.mul_apply]
  choose rFun hrFun using hψ_mem
  have hrMul (y₁ y₂ : F) : rFun (y₁ * y₂) = rFun y₁ * rFun y₂ :=
    hev_inj (by rw [map_mul, hrFun, hrFun, hrFun, map_mul])
  let rbar : F →ₜ* P ⧸ Φ := ⟨MonoidHom.mk' rFun hrMul,
    hev_closed.isInducing.continuous_iff.mpr (ψ.continuous.congr fun y ↦ (hrFun y).symm)⟩
  have hrbar_eval (y : F) (χ : V) :
      ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ).toMul (rbar y) = (σ χ).toMul y :=
    congrFun (hrFun y) χ
  refine ⟨rbar, ContinuousMonoidHom.ext fun x ↦ hev_inj (funext fun χ ↦ ?_), hrbar_eval⟩
  simp only [ev, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [hrbar_eval (ι x) χ, frattiniQuotientDualEquiv_symm_apply_mk]
  simpa [ContinuousMonoidHom.toMul_continuousZModDualMap_apply] using
    DFunLike.congr_fun (congrArg Additive.toMul (LinearMap.congr_fun hσ χ)) x

/-! ##### Helper 2: Arbitrary-Rank Pro-$p$ Endomorphism Automorphism Lemma -/

private theorem isProP_endomorphism_bijective_of_frattini {p : ℕ} [hp : Fact p.Prime]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P]
    (hP : IsProP p P) (f : P →ₜ* P) (hfrat : ∀ x : P, x⁻¹ * f x ∈ proPFrattini p P) :
    Function.Bijective f := by
  have h1 (x : P) : x⁻¹ * f.toMonoidHom x ∈ pLowerCentralSeries p P 1 := by
    rw [pLowerCentralSeries_one_eq_proPFrattini hp.out]; exact hfrat x
  refine ⟨?_, hP.surjective_of_forall_inv_mul_mem_proPFrattini f.continuous hfrat⟩
  change Function.Injective f.toMonoidHom; rw [← MonoidHom.ker_eq_bot_iff]
  refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
  have hmem (k : ℕ) : x ∈ pLowerCentralSeries p P k := by
    induction k with
    | zero => exact mem_pLowerCentralSeries_zero p x
    | succ k ih =>
      have h := inv_mul_apply_mem_pLowerCentralSeries f.toMonoidHom f.continuous h1 ih
      rw [MonoidHom.mem_ker.mp hx, mul_one, add_comm] at h
      simpa using (pLowerCentralSeries p P (k + 1)).inv_mem h
  have hinf : x ∈ ⨅ k, pLowerCentralSeries p P k := Subgroup.mem_iInf.mpr hmem
  rwa [hP.iInf_pLowerCentralSeries_eq_bot hp.out, Subgroup.mem_bot] at hinf

/-! ##### Helper 3: Lifting Along a Surjection with Pro-$p$ Kernel from `HasPGroupSolutions` -/

private theorem exists_continuous_lift_of_hasPGroupSolutions_of_isProP_ker {p : ℕ}
    {G : Type u} {A : Type v} {B : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [TotallyDisconnectedSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (hG : HasPGroupSolutions p G) (α : A →ₜ* B) (hα : Function.Surjective α)
    (hkerP : IsProP p α.toMonoidHom.ker) (f : G →ₜ* B) : ∃ φ : G →ₜ* A, α.comp φ = f := by
  classical
  let R := (α.toMonoidHom.comp (MonoidHom.fst A G)).eqLocus
    (f.toMonoidHom.comp (MonoidHom.snd A G))
  have hRclosed : IsClosed (R : Set (A × G)) :=
    isClosed_eq (α.continuous.comp continuous_fst) (f.continuous.comp continuous_snd)
  obtain ⟨H, hH⟩ := Subgroup.exists_minimal_isClosed_le R hRclosed fun g ↦ hα (f g)
  obtain ⟨hHR, hHclosed, hHsurj⟩ := hH.prop
  have hquot_map (U : OpenNormalSubgroup A) : ∃ δ : G →ₜ* A ⧸ U.toSubgroup,
      ∀ g : G, ∃ a : A, (a, g) ∈ H ∧ QuotientGroup.mk' U.toSubgroup a = δ g := by
    let s : H →* G := (MonoidHom.snd A G).comp H.subtype
    have hsquot : Topology.IsQuotientMap s :=
      (isClosedMap_snd_of_compactSpace.comp hHclosed.isClosedMap_subtype_val).isQuotientMap
        (continuous_snd.comp continuous_subtype_val) fun g ↦ by
          obtain ⟨a, ha⟩ := hHsurj g; exact ⟨⟨(a, g), ha⟩, rfl⟩
    let t : H →* A ⧸ U.toSubgroup :=
      (QuotientGroup.mk' U.toSubgroup).comp ((MonoidHom.fst A G).comp H.subtype)
    let τ := t.rangeRestrict; let K := s.ker.map τ
    have : K.Normal := Subgroup.Normal.map inferInstance τ t.rangeRestrict_surjective
    have : DiscreteTopology (t.range ⧸ K) := QuotientGroup.discreteTopology (isOpen_discrete _)
    let π := (QuotientGroup.mk' K).comp τ
    have hle : s.ker ≤ π.ker := fun h hh ↦
      (QuotientGroup.eq_one_iff (τ h)).mpr (Subgroup.mem_map.mpr ⟨h, hh, rfl⟩)
    have hπcont : Continuous π := QuotientGroup.continuous_mk.comp
      ((QuotientGroup.continuous_mk.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)
    let β := ContinuousMonoidHom.liftOfIsQuotientMap ⟨s, hsquot.continuous⟩ hsquot ⟨π, hπcont⟩ hle
    have hβ (h : H) : β (s h) = π h :=
      ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply ⟨s, hsquot.continuous⟩ hsquot
        ⟨π, hπcont⟩ hle h
    have hKp : IsPGroup p (QuotientGroup.mk' K).ker := by
      rw [QuotientGroup.ker_mk']
      have hK_le : K.map t.range.subtype ≤
          α.toMonoidHom.ker.map (QuotientGroup.mk' U.toSubgroup) := by
        rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        have hr : α (h : A × G).1 = f (h : A × G).2 := hHR h.2
        rw [show (h : A × G).2 = 1 from hh, map_one] at hr; exact ⟨(h : A × G).1, hr, rfl⟩
      exact (hkerP.isPGroup_map_mk' U).of_injective
        ((Subgroup.inclusion hK_le).comp (Subgroup.equivMapOfInjective K t.range.subtype
          Subtype.val_injective).toMonoidHom)
        ((Subgroup.inclusion_injective hK_le).comp
          (Subgroup.equivMapOfInjective K t.range.subtype Subtype.val_injective).injective)
    have : Finite t.range := Finite.of_injective _ Subtype.val_injective
    obtain ⟨γ, hγ, hγβ⟩ := hG.exists_comp_eq (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      hKp β.toMonoidHom ((MonoidHom.continuous_iff_isOpen_ker _).mp β.continuous)
    refine ⟨⟨t.range.subtype.comp γ,
      continuous_subtype_val.comp (γ.continuous_iff_isOpen_ker.mpr hγ)⟩, fun g ↦ ?_⟩
    obtain ⟨h, hh⟩ := hsquot.surjective g
    have hquot : QuotientGroup.mk' K (τ h) = QuotientGroup.mk' K (γ g) :=
      (hβ h).symm.trans ((congrArg β hh).trans (DFunLike.congr_fun hγβ g).symm)
    obtain ⟨k, hk, hkτ⟩ := Subgroup.mem_map.mp (QuotientGroup.eq.mp hquot)
    have hsg : s (h * k) = g := by rw [map_mul, hh, MonoidHom.mem_ker.mp hk, mul_one]
    have hτhk : τ (h * k) = γ g := by rw [map_mul, hkτ, mul_inv_cancel_left]
    refine ⟨(h * k).1.1, ?_, congrArg Subtype.val hτhk⟩
    have hm := (h * k).2; change ((h * k).1.1, g) ∈ H
    rwa [← hsg, show s (h * k) = (h * k).1.2 from rfl, Prod.mk.eta]
  have hlevels (U : OpenNormalSubgroup A) : ∃ δ : G →ₜ* A ⧸ U.toSubgroup,
      ∀ a g, (a, g) ∈ H → QuotientGroup.mk' U.toSubgroup a = δ g := by
    obtain ⟨δ, hδ⟩ := hquot_map U
    let L := H ⊓ ((QuotientGroup.mk' U.toSubgroup).comp (MonoidHom.fst A G)).eqLocus
      (δ.toMonoidHom.comp (MonoidHom.snd A G))
    have hLclosed : IsClosed (L : Set (A × G)) := hHclosed.inter
      (isClosed_eq (QuotientGroup.continuous_mk.comp continuous_fst)
        (δ.continuous.comp continuous_snd))
    exact ⟨δ, fun a g ha ↦ (hH.le_of_le ⟨inf_le_left.trans hHR, hLclosed, fun g' ↦ by
      obtain ⟨a', ha', hδa'⟩ := hδ g'; exact ⟨a', ha', hδa'⟩⟩ inf_le_left ha).2⟩
  choose δ hδ using hlevels
  let β : ∀ U, LevelSolution α hα f U := fun U ↦ ⟨δ U, fun g ↦ by
    obtain ⟨a, ha⟩ := hHsurj g; rw [← hδ U a g ha, QuotientGroup.mk'_apply, levelMap_mk]
    exact congrArg (QuotientGroup.mk' (levelImage α hα U).toSubgroup) (hHR ha)⟩
  have hβ : ∀ ⦃V U : OpenNormalSubgroup A⦄ (hVU : V ≤ U),
      levelSolutionMap α hα f hVU (β V) = β U := fun V U hVU ↦ Subtype.ext <|
    ContinuousMonoidHom.ext fun g ↦ by
      simp only [levelSolutionMap_apply, β]
      obtain ⟨a, ha⟩ := hHsurj g; rw [← hδ V a g ha, ← hδ U a g ha]
      exact DFunLike.congr_fun (QuotientGroup.mapOfLE_comp_mk' hVU) a
  exact ⟨(exists_continuous_lift_of_compatible_levelSolutions α hα f β hβ).choose,
    (exists_continuous_lift_of_compatible_levelSolutions α hα f β hβ).choose_spec.1⟩

/-- **Direct-factor criterion for projective pro-`p` groups**:
if `ι : P →ₜ* F` is a continuous homomorphism from a profinite pro-`p` group `P` to a projective
profinite group `F` inducing a surjection on continuous `𝔽_p`-duals, then `ι` admits a continuous
homomorphic retraction `r : F →ₜ* P` with `r.comp ι = id`. -/
theorem exists_proP_retract_of_surjective_dual {p : ℕ} [Fact p.Prime] {P F : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] [Group F] [TopologicalSpace F] (hP : IsProP p P)
    (hproj : IsProjective.{u, u, u} p F) (ι : P →ₜ* F)
    (hdual : Function.Surjective (ι.continuousZModDualMap (n := p))) :
    ∃ r : F →ₜ* P, r.comp ι = ContinuousMonoidHom.id P := by
  obtain ⟨σ, hσ⟩ := (ι.continuousZModDualMap (n := p)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hdual)
  obtain ⟨rbar, hrbar, -⟩ := exists_frattiniRetract_of_dualSection ι σ hσ
  let qP := Subgroup.quotientMkContinuousMonoidHom (proPFrattini p P)
  have hqP_surj : Function.Surjective qP := fun z ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨x, Subgroup.quotientMkContinuousMonoidHom_apply _ x⟩
  obtain ⟨r₀, hr₀⟩ := hproj.exists_continuous_lift hP qP hqP_surj rbar
  let f : P →ₜ* P := r₀.comp ι
  have hfrat (x : P) : x⁻¹ * f x ∈ proPFrattini p P := QuotientGroup.eq.mp (by
    have h1 := DFunLike.congr_fun hr₀ (ι x); have h2 := DFunLike.congr_fun hrbar x
    simpa [f, qP, Subgroup.quotientMkContinuousMonoidHom_apply] using (h1.trans h2).symm)
  let e : P ≃ₜ* P :=
    let e0 := MulEquiv.ofBijective f.toMonoidHom
      (isProP_endomorphism_bijective_of_frattini hP f hfrat)
    ContinuousMulEquiv.mk e0 f.continuous
      (f.continuous.continuous_symm_of_equiv_compact_to_t2 (f := e0.toEquiv))
  exact ⟨(e.symm : P →ₜ* P).comp r₀, ContinuousMonoidHom.ext fun x ↦ e.symm_apply_apply x⟩

/-! ##### Helper 4: Conjugation Action and Exact-Sequence Kernel Equivalence -/

private noncomputable def equivKerOfExact {P Δ Γ : Type u} [Group P] [TopologicalSpace P]
    [CompactSpace P] [Group Δ] [TopologicalSpace Δ] [T2Space Δ] [Group Γ] [TopologicalSpace Γ]
    (iP : P →ₜ* Δ) (qΔ : Δ →ₜ* Γ) (hiP_inj : Function.Injective iP)
    (hexact : iP.toMonoidHom.range = qΔ.toMonoidHom.ker) : P ≃ₜ* qΔ.toMonoidHom.ker :=
  let e0 := MulEquiv.ofBijective
    (iP.toMonoidHom.codRestrict qΔ.toMonoidHom.ker fun x ↦ hexact ▸ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ hiP_inj (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hexact.symm ▸ hy; exact ⟨x, rfl⟩⟩
  ContinuousMulEquiv.mk e0 (iP.continuous.subtype_mk _)
    ((iP.continuous.subtype_mk _).continuous_symm_of_equiv_compact_to_t2 (f := e0.toEquiv))

private theorem exists_dualActionOfExtension {p : ℕ} [Fact p.Prime] {P Δ Γ : Type u}
    [Group P] [TopologicalSpace P] [CompactSpace P] [Group Δ] [TopologicalSpace Δ]
    [IsTopologicalGroup Δ] [T2Space Δ] [Group Γ] [TopologicalSpace Γ] (iP : P →ₜ* Δ)
    (qΔ : Δ →ₜ* Γ) (hiP_inj : Function.Injective iP) (hqΔ_surj : Function.Surjective qΔ)
    (hexact : iP.toMonoidHom.range = qΔ.toMonoidHom.ker) :
    ∃ inst : DistribMulAction Γ (continuousZModDual p P),
      ∀ (d : Δ) (χ : continuousZModDual p P) (x y : P),
        iP y = d⁻¹ * iP x * d → (inst.smul (qΔ d) χ).toMul x = χ.toMul y := by
  classical
  have hconj_mem (d : Δ) (x : P) : ∃ y : P, iP y = d * iP x * d⁻¹ :=
    (hexact ▸ qΔ.toMonoidHom.normal_ker.conj_mem (iP x) (hexact ▸ ⟨x, rfl⟩) d :
      d * iP x * d⁻¹ ∈ iP.toMonoidHom.range)
  let cFun (d : Δ) (x : P) : P := (hconj_mem d x).choose
  have hcSpec (d : Δ) (x : P) : iP (cFun d x) = d * iP x * d⁻¹ := (hconj_mem d x).choose_spec
  let conjAut (d : Δ) : P →ₜ* P := ⟨MonoidHom.mk' (cFun d) fun x y ↦ hiP_inj (by
      rw [map_mul, hcSpec, hcSpec, hcSpec, map_mul]; group),
    (iP.continuous.isClosedEmbedding hiP_inj).isInducing.continuous_iff.mpr
      (((continuous_const.mul iP.continuous).mul continuous_const).congr fun x ↦ (hcSpec d x).symm)⟩
  have hdual_eq (d₁ d₂ : Δ) (χ : continuousZModDual p P) (hq : qΔ d₁ = qΔ d₂) :
      (conjAut d₁⁻¹).continuousZModDualMap (n := p) χ =
        (conjAut d₂⁻¹).continuousZModDualMap (n := p) χ := by
    obtain ⟨z, hz⟩ : d₁⁻¹ * d₂ ∈ iP.toMonoidHom.range := by
      rw [hexact, MonoidHom.mem_ker, map_mul, map_inv]; exact inv_mul_eq_one.mpr hq
    refine Additive.toMul.injective (ContinuousMonoidHom.ext fun x ↦ ?_)
    have hconj : conjAut d₁⁻¹ x = z * conjAut d₂⁻¹ x * z⁻¹ := hiP_inj (by
      rw [map_mul, map_mul, map_inv, show iP z = d₁⁻¹ * d₂ from hz]
      change iP (cFun _ _) = _ * iP (cFun _ _) * _; rw [hcSpec, hcSpec]; group)
    simp only [ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
    rw [hconj, map_mul, map_mul, map_inv, mul_comm (χ.toMul z), mul_inv_cancel_right]
  let act (g : Γ) (χ : continuousZModDual p P) : continuousZModDual p P :=
    (conjAut (hqΔ_surj g).choose⁻¹).continuousZModDualMap (n := p) χ
  have hact (d : Δ) (χ : continuousZModDual p P) :
      act (qΔ d) χ = (conjAut d⁻¹).continuousZModDualMap (n := p) χ :=
    hdual_eq _ d χ (hqΔ_surj (qΔ d)).choose_spec
  let inst : DistribMulAction Γ (continuousZModDual p P) :=
    { smul := act, smul_zero := fun _ ↦ map_zero _, smul_add := fun _ ↦ map_add _,
      one_smul := fun χ ↦ by
        change act 1 χ = χ; rw [show (1 : Γ) = qΔ 1 from (map_one qΔ).symm, hact]
        refine Additive.toMul.injective (ContinuousMonoidHom.ext fun x ↦ ?_)
        simp only [ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
        rw [show conjAut 1⁻¹ x = x from hiP_inj (by change iP (cFun _ _) = _; rw [hcSpec]; group)],
      mul_smul := fun g₁ g₂ χ ↦ by
        change act (g₁ * g₂) χ = act g₁ (act g₂ χ)
        obtain ⟨d₁, rfl⟩ := hqΔ_surj g₁; obtain ⟨d₂, rfl⟩ := hqΔ_surj g₂
        rw [← map_mul, hact, hact, hact]
        refine Additive.toMul.injective (ContinuousMonoidHom.ext fun x ↦ ?_)
        simp only [ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
        rw [show conjAut (d₁ * d₂)⁻¹ x = conjAut d₂⁻¹ (conjAut d₁⁻¹ x) from hiP_inj (by
          change iP (cFun _ _) = iP (cFun _ (cFun _ _)); rw [hcSpec, hcSpec, hcSpec]; group)] }
  refine ⟨inst, fun d χ x y hy ↦ ?_⟩
  change (act (qΔ d) χ).toMul x = χ.toMul y
  rw [hact, ContinuousMonoidHom.toMul_continuousZModDualMap_apply,
    show conjAut d⁻¹ x = y from hiP_inj (by change iP (cFun _ _) = _; rw [hcSpec, hy]; group)]

private theorem equivariant_dualMap_of_extension {p : ℕ} [Fact p.Prime] {P Δ Pt Δt Γ : Type u}
    [Group P] [TopologicalSpace P] [Group Δ] [TopologicalSpace Δ] [Group Pt] [TopologicalSpace Pt]
    [Group Δt] [TopologicalSpace Δt] [Group Γ] [TopologicalSpace Γ]
    (iP : P →ₜ* Δ) (qΔ : Δ →ₜ* Γ) (hqΔ_surj : Function.Surjective qΔ)
    (hexact : iP.toMonoidHom.range = qΔ.toMonoidHom.ker) (iPt : Pt →ₜ* Δt) (qΔt : Δt →ₜ* Γ)
    (ι : P →ₜ* Pt) (τ : Δ →ₜ* Δt) (hsqL : τ.comp iP = iPt.comp ι) (hsqR : qΔt.comp τ = qΔ)
    [DistribMulAction Γ (continuousZModDual p P)] [DistribMulAction Γ (continuousZModDual p Pt)]
    (hsmulP : ∀ (d : Δ) (χ : continuousZModDual p P) (x y : P),
      iP y = d⁻¹ * iP x * d → (qΔ d • χ).toMul x = χ.toMul y)
    (hsmulPt : ∀ (dt : Δt) (χ : continuousZModDual p Pt) (x y : Pt),
      iPt y = dt⁻¹ * iPt x * dt → (qΔt dt • χ).toMul x = χ.toMul y)
    (g : Γ) (χ : continuousZModDual p Pt) :
    ι.continuousZModDualMap (n := p) (g • χ) = g • ι.continuousZModDualMap (n := p) χ := by
  obtain ⟨d, rfl⟩ := hqΔ_surj g
  refine Additive.toMul.injective (ContinuousMonoidHom.ext fun x ↦ ?_)
  obtain ⟨y, hy⟩ : d⁻¹ * iP x * d ∈ iP.toMonoidHom.range :=
    hexact ▸ qΔ.toMonoidHom.normal_ker.conj_mem' (iP x) (hexact ▸ ⟨x, rfl⟩) d
  have hsqL' (z : P) : τ (iP z) = iPt (ι z) := DFunLike.congr_fun hsqL z
  have hsqR' : qΔ d = qΔt (τ d) := (DFunLike.congr_fun hsqR d).symm
  have hyt : iPt (ι y) = (τ d)⁻¹ * iPt (ι x) * τ d := by
    rw [← hsqL' y, ← hsqL' x, show iP y = _ from hy, map_mul, map_mul, map_inv]
  rw [ContinuousMonoidHom.toMul_continuousZModDualMap_apply,
    show (qΔ d • ι.continuousZModDualMap (n := p) χ).toMul x = _ from hsmulP d _ x y hy,
    hsqR', show (qΔt (τ d) • χ).toMul (ι x) = _ from hsmulPt (τ d) χ (ι x) (ι y) hyt,
    ContinuousMonoidHom.toMul_continuousZModDualMap_apply]

private theorem isNormal_frattiniRetractKer_map {p : ℕ} [Fact p.Prime] {P Pt Δt Γ : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group Pt] [TopologicalSpace Pt]
    [Group Δt] [TopologicalSpace Δt] [Group Γ] [TopologicalSpace Γ]
    (iPt : Pt →ₜ* Δt) (qΔt : Δt →ₜ* Γ) (hexact_t : iPt.toMonoidHom.range = qΔt.toMonoidHom.ker)
    [DistribMulAction Γ (continuousZModDual p P)] [DistribMulAction Γ (continuousZModDual p Pt)]
    (hsmulPt : ∀ (dt : Δt) (χ : continuousZModDual p Pt) (x y : Pt),
      iPt y = dt⁻¹ * iPt x * dt → (qΔt dt • χ).toMul x = χ.toMul y)
    (σ : continuousZModDual p P →ₗ[ZMod p] continuousZModDual p Pt)
    (hσ_eq : ∀ (g : Γ) (v : continuousZModDual p P), σ (g • v) = g • σ v)
    (rbar : Pt →ₜ* P ⧸ proPFrattini p P)
    (hrbar_eval : ∀ (y : Pt) (χ : continuousZModDual p P),
      ((frattiniQuotientDualEquiv (p := p) (G := P)).symm χ).toMul (rbar y) = (σ χ).toMul y) :
    (rbar.toMonoidHom.ker.map iPt.toMonoidHom).Normal := ⟨by
  rintro _ ⟨x, hx, rfl⟩ dt
  obtain ⟨y, hy⟩ : dt * iPt x * dt⁻¹ ∈ iPt.toMonoidHom.range :=
    hexact_t ▸ qΔt.toMonoidHom.normal_ker.conj_mem (iPt x) (hexact_t ▸ ⟨x, rfl⟩) dt
  refine ⟨y, ?_, hy⟩; obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (rbar y); change rbar y = 1
  rw [← hw, QuotientGroup.eq_one_iff, proPFrattini_eq_iInf_ker, Subgroup.mem_iInf]; intro χ
  have h2 := hsmulPt dt (σ (qΔt dt⁻¹ • Additive.ofMul χ)) y x
    (by rw [show iPt y = _ from hy]; group)
  have hcan : qΔt dt • σ (qΔt dt⁻¹ • Additive.ofMul χ) = σ (Additive.ofMul χ) := by
    rw [hσ_eq (qΔt dt⁻¹), ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  change (Additive.ofMul χ).toMul w = 1
  rw [← frattiniQuotientDualEquiv_symm_apply_mk, hw, hrbar_eval y, ← hcan]
  exact h2.trans ((hrbar_eval x _).symm.trans (by rw [show rbar x = 1 from hx, map_one]))⟩

private theorem bijective_quotientMap_frattiniRetract {p : ℕ} {P Δ Pt Δt Γ : Type u}
    [Group P] [TopologicalSpace P] [Group Δ] [Group Pt] [Group Δt] [Group Γ]
    (iP : P →* Δ) (qΔ : Δ →* Γ) (hqΔ_surj : Function.Surjective qΔ) (hexact : iP.range = qΔ.ker)
    (iPt : Pt →* Δt) (qΔt : Δt →* Γ) (hiPt_inj : Function.Injective iPt)
    (hexact_t : iPt.range = qΔt.ker) (ι : P →* Pt) (τ : Δ →* Δt)
    (hsqL : ∀ x, τ (iP x) = iPt (ι x)) (hsqR : ∀ d, qΔt (τ d) = qΔ d)
    (rbar : Pt →* P ⧸ proPFrattini p P) (hrbar_ι : ∀ x, rbar (ι x) = (x : P ⧸ proPFrattini p P))
    [(proPFrattini p P |>.map iP).Normal] [(rbar.ker.map iPt).Normal]
    (hNleK : (proPFrattini p P).map iP ≤ (rbar.ker.map iPt).comap τ) :
    Function.Bijective (QuotientGroup.map _ _ τ hNleK) := by
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff]; refine eq_bot_iff.mpr fun z hz ↦ ?_
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨xt, hxt, hxt_eq⟩ := (QuotientGroup.eq_one_iff (τ d)).mp hz
    have hqd : d ∈ qΔ.ker := by
      change qΔ d = 1; rw [← hsqR d, ← show iPt xt = τ d from hxt_eq]
      exact (hexact_t ▸ ⟨xt, rfl⟩ : iPt xt ∈ qΔt.ker)
    obtain ⟨x, rfl⟩ := hexact.symm ▸ hqd
    have hιx : ι x = xt := hiPt_inj ((hsqL x).symm.trans hxt_eq.symm)
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff (iP x)).mpr
      ⟨x, (QuotientGroup.eq_one_iff x).mp (by rw [← hrbar_ι x, hιx]; exact hxt), rfl⟩)
  · obtain ⟨dt, rfl⟩ := QuotientGroup.mk_surjective z; obtain ⟨d, hd⟩ := hqΔ_surj (qΔt dt)
    obtain ⟨xt, hxt⟩ : (τ d)⁻¹ * dt ∈ iPt.range := by
      rw [hexact_t, MonoidHom.mem_ker, map_mul, map_inv]
      exact inv_mul_eq_one.mpr ((hsqR d).trans hd)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (rbar xt)
    refine ⟨(d * iP x : Δ ⧸ (proPFrattini p P).map iP),
      QuotientGroup.eq.mpr ⟨(ι x)⁻¹ * xt, ?_, ?_⟩⟩
    · change rbar ((ι x)⁻¹ * xt) = 1; rw [map_mul, map_inv, hrbar_ι x, hx, inv_mul_cancel]
    · change iPt ((ι x)⁻¹ * xt) = (τ (d * iP x))⁻¹ * dt
      rw [map_mul, map_inv, ← hsqL x, show iPt xt = _ from hxt, map_mul, mul_inv_rev, mul_assoc]

private theorem bijective_endomorphism_of_frattini_mod {p : ℕ} [Fact p.Prime] {P Δ Γ : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    [TotallyDisconnectedSpace Δ] [Group Γ] [TopologicalSpace Γ]
    (hP : IsProP p P) (iP : P →ₜ* Δ) (qΔ : Δ →ₜ* Γ) (hiP_inj : Function.Injective iP)
    (hexact : iP.toMonoidHom.range = qΔ.toMonoidHom.ker) (f : Δ →ₜ* Δ)
    (hqf : ∀ d, qΔ (f d) = qΔ d)
    (hf_modN : ∀ d : Δ, d⁻¹ * f d ∈ (proPFrattini p P).map iP.toMonoidHom) :
    Function.Bijective f := by
  classical
  have hfP_mem (x : P) : ∃ y : P, iP y = f (iP x) := by
    obtain ⟨y, -, hy⟩ := hf_modN (iP x)
    exact ⟨x * y, by rw [map_mul, show iP y = _ from hy, mul_inv_cancel_left]⟩
  let gFun (x : P) : P := (hfP_mem x).choose
  have hgSpec (x : P) : iP (gFun x) = f (iP x) := (hfP_mem x).choose_spec
  let fP : P →ₜ* P := ⟨MonoidHom.mk' gFun fun x y ↦ hiP_inj (by
      rw [map_mul, hgSpec, hgSpec, hgSpec, map_mul, map_mul]),
    (iP.continuous.isClosedEmbedding hiP_inj).isInducing.continuous_iff.mpr
      ((f.continuous.comp iP.continuous).congr fun x ↦ (hgSpec x).symm)⟩
  have hfP_spec (x : P) : iP (fP x) = f (iP x) := hgSpec x
  have hfP_bij : Function.Bijective fP := isProP_endomorphism_bijective_of_frattini hP fP fun x ↦ by
    obtain ⟨y, hy, hyeq⟩ := hf_modN (iP x)
    have hxy : y = x⁻¹ * fP x := hiP_inj (by rw [map_mul, map_inv, hfP_spec x]; exact hyeq)
    rwa [← hxy]
  refine ⟨?_, fun d ↦ ?_⟩
  · change Function.Injective f.toMonoidHom; rw [← MonoidHom.ker_eq_bot_iff]
    refine eq_bot_iff.mpr fun d hd ↦ Subgroup.mem_bot.mpr ?_
    obtain ⟨x, rfl⟩ := hexact.symm ▸ (show d ∈ qΔ.toMonoidHom.ker by
      change qΔ d = 1; rw [← hqf d, show f d = 1 from hd, map_one])
    have hx1 : x = 1 := hfP_bij.1 (by
      rw [map_one]; exact hiP_inj (by rw [hfP_spec x, map_one]; exact hd))
    rw [hx1, map_one]
  · obtain ⟨y, -, hy⟩ := hf_modN d; obtain ⟨z, hz⟩ := hfP_bij.2 y
    refine ⟨d * iP z⁻¹, ?_⟩
    rw [map_mul, map_inv, map_inv, ← hfP_spec z, hz, show iP y = _ from hy]; group

/-- **Equivariant pro-`p` retraction criterion (arbitrary rank)**:
for a commutative diagram of exact sequences `1 → P → Δ → Γ → 1` mapping to `1 → P̃ → Δ̃ → Γ → 1`
over finite prime-to-`p` `Γ` with `P, P̃` pro-`p`, `P̃` projective pro-`p`, and surjective induced
map on continuous `𝔽_p`-duals, `τ : Δ →ₜ* Δ̃` admits a continuous homomorphic retraction
`r : Δ̃ →ₜ* Δ` over `Γ` (`r ∘ τ = id` and `qΔ ∘ r = qΔ̃`). -/
theorem exists_equivariant_proP_retract_of_surjective_dual {p : ℕ} [hp : Fact p.Prime]
    {P Δ Pt Δt Γ : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    [CompactSpace Δ] [TotallyDisconnectedSpace Δ] [Group Pt] [TopologicalSpace Pt]
    [IsTopologicalGroup Pt] [CompactSpace Pt] [TotallyDisconnectedSpace Pt]
    [Group Δt] [TopologicalSpace Δt] [IsTopologicalGroup Δt] [CompactSpace Δt]
    [TotallyDisconnectedSpace Δt] [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
    (hcop : Nat.Coprime (Nat.card Γ) p) (iP : P →ₜ* Δ) (qΔ : Δ →ₜ* Γ)
    (hiP_inj : Function.Injective iP) (hqΔ_surj : Function.Surjective qΔ)
    (hexact : iP.toMonoidHom.range = qΔ.toMonoidHom.ker) (iPt : Pt →ₜ* Δt) (qΔt : Δt →ₜ* Γ)
    (hiPt_inj : Function.Injective iPt) (hqΔt_surj : Function.Surjective qΔt)
    (hexact_t : iPt.toMonoidHom.range = qΔt.toMonoidHom.ker) (ι : P →ₜ* Pt) (τ : Δ →ₜ* Δt)
    (hsqL : τ.comp iP = iPt.comp ι) (hsqR : qΔt.comp τ = qΔ) (hP : IsProP p P) (hPt : IsProP p Pt)
    (hprojPt : IsProjective.{u, u, u} p Pt)
    (hdual : Function.Surjective (ι.continuousZModDualMap (n := p))) :
    ∃ r : Δt →ₜ* Δ, r.comp τ = ContinuousMonoidHom.id Δ ∧ qΔ.comp r = qΔt := by
  classical
  let eP := equivKerOfExact iP qΔ hiP_inj hexact
  let ePt := equivKerOfExact iPt qΔt hiPt_inj hexact_t
  let N : Subgroup Δ := (proPFrattini p P).map iP.toMonoidHom
  have hN_eq : N = (proPFrattini p qΔ.toMonoidHom.ker).map qΔ.toMonoidHom.ker.subtype := by
    rw [← eP.map_proPFrattini_eq, Subgroup.map_map]; rfl
  have : N.Normal := hN_eq ▸ (isTopCharacteristic_proPFrattini p).map_subtype_normal
  have : IsClosed (N : Set Δ) := by
    rw [Subgroup.coe_map]; exact (isClosed_proPFrattini.isCompact.image iP.continuous).isClosed
  obtain ⟨instP, hsmulP⟩ := exists_dualActionOfExtension (p := p) iP qΔ hiP_inj hqΔ_surj hexact
  obtain ⟨instPt, hsmulPt⟩ :=
    exists_dualActionOfExtension (p := p) iPt qΔt hiPt_inj hqΔt_surj hexact_t
  let _ : DistribMulAction Γ (continuousZModDual p P) := instP
  let _ : DistribMulAction Γ (continuousZModDual p Pt) := instPt
  have _ : SMulCommClass (ZMod p) Γ (continuousZModDual p P) := ⟨fun c _ _ ↦ by
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_comm]⟩
  have _ : SMulCommClass (ZMod p) Γ (continuousZModDual p Pt) := ⟨fun c _ _ ↦ by
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_comm]⟩
  obtain ⟨σ, hσ_eq, hσ_sec⟩ := exists_equivariant_rightInverse_zmod hcop
    (ι.continuousZModDualMap (n := p))
    (equivariant_dualMap_of_extension iP qΔ hqΔ_surj hexact iPt qΔt ι τ hsqL hsqR hsmulP hsmulPt)
    hdual
  obtain ⟨rbar, hrbar_comp, hrbar_eval⟩ := exists_frattiniRetract_of_dualSection ι σ hσ_sec
  have hrbar_ι (x : P) : rbar (ι x) = (x : P ⧸ proPFrattini p P) := by
    simpa [Subgroup.quotientMkContinuousMonoidHom_apply] using DFunLike.congr_fun hrbar_comp x
  let K : Subgroup Δt := rbar.toMonoidHom.ker.map iPt.toMonoidHom
  have : IsClosed (K : Set Δt) := by
    rw [Subgroup.coe_map]
    exact ((isClosed_singleton.preimage rbar.continuous).isCompact.image iPt.continuous).isClosed
  have : K.Normal :=
    isNormal_frattiniRetractKer_map iPt qΔt hexact_t hsmulPt σ hσ_eq rbar hrbar_eval
  have hNleK : N ≤ K.comap τ.toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩; refine ⟨ι x, ?_, (DFunLike.congr_fun hsqL x).symm⟩
    change rbar (ι x) = 1; rw [hrbar_ι x]; exact (QuotientGroup.eq_one_iff x).mpr hx
  let τbar := QuotientGroup.map N K τ.toMonoidHom hNleK
  have hτbar_cont : Continuous τbar := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp τ.continuous)
  have hτbar_bij : Function.Bijective τbar := bijective_quotientMap_frattiniRetract iP.toMonoidHom
    qΔ.toMonoidHom hqΔ_surj hexact iPt.toMonoidHom qΔt.toMonoidHom hiPt_inj hexact_t
    ι.toMonoidHom τ.toMonoidHom (DFunLike.congr_fun hsqL) (DFunLike.congr_fun hsqR)
    rbar.toMonoidHom hrbar_ι hNleK
  let ebar : Δ ⧸ N ≃ₜ* Δt ⧸ K :=
    let e0 := MulEquiv.ofBijective τbar hτbar_bij
    ContinuousMulEquiv.mk e0 hτbar_cont
      (hτbar_cont.continuous_symm_of_equiv_compact_to_t2 (f := e0.toEquiv))
  let sbar : Δt →ₜ* Δ ⧸ N :=
    (ebar.symm : Δt ⧸ K →ₜ* Δ ⧸ N).comp (Subgroup.quotientMkContinuousMonoidHom K)
  let U : OpenSubgroup Δt :=
    ⟨qΔt.toMonoidHom.ker, (MonoidHom.continuous_iff_isOpen_ker qΔt.toMonoidHom).mp qΔt.continuous⟩
  have hU_idx : ¬ p ∣ U.toSubgroup.index := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qΔt.toMonoidHom hqΔt_surj).toEquiv]
    exact fun hdvd ↦ hp.out.not_dvd_one (Nat.dvd_gcd hdvd dvd_rfl |>.trans (by rw [hcop]))
  have hsolΔt : HasPGroupSolutions p Δt :=
    (((hprojPt.cohomologicalDimensionLE_one hp.out.ne_zero hPt).of_continuousMulEquiv
      ePt.symm).of_not_dvd_index hp.out U hU_idx).hasElementaryAbelianSolutions.hasPGroupSolutions
  let mkN := Subgroup.quotientMkContinuousMonoidHom N
  have hmkN_surj : Function.Surjective mkN := fun z ↦
    let ⟨x, hx⟩ := QuotientGroup.mk_surjective z
    ⟨x, (Subgroup.quotientMkContinuousMonoidHom_apply _ x).trans hx⟩
  have hkerN_P : IsProP p mkN.toMonoidHom.ker := by
    have hke (d : Δ) : d ∈ mkN.toMonoidHom.ker ↔ d ∈ N := by
      rw [MonoidHom.mem_ker, show mkN.toMonoidHom d = (d : Δ ⧸ N) from
        Subgroup.quotientMkContinuousMonoidHom_apply N d, QuotientGroup.eq_one_iff]
    let g : proPFrattini p P →* mkN.toMonoidHom.ker :=
      (iP.toMonoidHom.comp (proPFrattini p P).subtype).codRestrict _ fun x ↦
        (hke _).mpr ⟨x.1, x.2, rfl⟩
    exact (hP.subgroup _).of_surjective g ((iP.continuous.comp continuous_subtype_val).subtype_mk _)
      fun y ↦ by obtain ⟨x, hx, hxy⟩ := (hke y.1).mp y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨r₀, hr₀⟩ := exists_continuous_lift_of_hasPGroupSolutions_of_isProP_ker hsolΔt mkN
    hmkN_surj hkerN_P sbar
  have hqΔ_r₀ : qΔ.comp r₀ = qΔt := ContinuousMonoidHom.ext fun dt ↦ by
    obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective (sbar dt)
    obtain ⟨x, -, hx⟩ := QuotientGroup.eq.mp (show (r₀ dt : Δ ⧸ N) = (d : Δ ⧸ N) by
      simpa [mkN, Subgroup.quotientMkContinuousMonoidHom_apply] using
        (DFunLike.congr_fun hr₀ dt).trans hd.symm)
    have hq1 : qΔ (r₀ dt) = qΔ d := inv_mul_eq_one.mp (by
      rw [← map_inv, ← map_mul, ← show iP x = (r₀ dt)⁻¹ * d from hx]
      exact (hexact ▸ ⟨x, rfl⟩ : iP x ∈ qΔ.toMonoidHom.ker))
    obtain ⟨xt, -, hxt⟩ := QuotientGroup.eq.mp (show (τ d : Δt ⧸ K) = (dt : Δt ⧸ K) from
      (show ebar (d : Δ ⧸ N) = (τ d : Δt ⧸ K) from rfl).symm.trans (by
        simpa [sbar, Subgroup.quotientMkContinuousMonoidHom_apply] using congrArg ebar hd))
    exact hq1.trans ((DFunLike.congr_fun hsqR d).symm.trans (inv_mul_eq_one.mp (by
      change (qΔt (τ d))⁻¹ * qΔt dt = 1; rw [← map_inv, ← map_mul, ← show iPt xt = _ from hxt]
      exact (hexact_t ▸ ⟨xt, rfl⟩ : iPt xt ∈ qΔt.toMonoidHom.ker))))
  have hq_f (d : Δ) : qΔ ((r₀.comp τ) d) = qΔ d :=
    (DFunLike.congr_fun hqΔ_r₀ (τ d)).trans (DFunLike.congr_fun hsqR d)
  have hf_modN (d : Δ) : d⁻¹ * (r₀.comp τ) d ∈ N := QuotientGroup.eq.mp (by
    have h2 : sbar (τ d) = (d : Δ ⧸ N) := by
      simp only [sbar, ContinuousMonoidHom.coe_comp, Function.comp_apply,
        Subgroup.quotientMkContinuousMonoidHom_apply]; exact ebar.symm_apply_apply (d : Δ ⧸ N)
    simpa [mkN, Subgroup.quotientMkContinuousMonoidHom_apply] using
      ((DFunLike.congr_fun hr₀ (τ d)).trans h2).symm)
  let e : Δ ≃ₜ* Δ :=
    let e0 := MulEquiv.ofBijective (r₀.comp τ).toMonoidHom
      (bijective_endomorphism_of_frattini_mod hP iP qΔ hiP_inj hexact (r₀.comp τ) hq_f hf_modN)
    ContinuousMulEquiv.mk e0 (r₀.comp τ).continuous
      ((r₀.comp τ).continuous.continuous_symm_of_equiv_compact_to_t2 (f := e0.toEquiv))
  refine ⟨(e.symm : Δ →ₜ* Δ).comp r₀, ContinuousMonoidHom.ext fun d ↦ e.symm_apply_apply d,
    ContinuousMonoidHom.ext fun dt ↦ ?_⟩
  change qΔ (e.symm (r₀ dt)) = qΔt dt
  rw [← hq_f (e.symm (r₀ dt)), show (r₀.comp τ) (e.symm (r₀ dt)) = r₀ dt from e.apply_symm_apply _]
  exact DFunLike.congr_fun hqΔ_r₀ dt
end EquivariantRetraction

/-! ### 4. Nontrivial Positive and Negative Witnesses -/
section Witnesses

/-- Positive witness: for distinct primes `q ≠ p`, `Multiplicative (ZMod q)` is nontrivial and
prime-to-`p`. -/
theorem isPrimeToP_zmod_of_ne_prime {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hne : q ≠ p) : Nontrivial (Multiplicative (ZMod q)) ∧
      IsPrimeToP p (Multiplicative (ZMod q)) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  refine ⟨⟨⟨1, Multiplicative.ofAdd (1 : ZMod q), fun h ↦
    zero_ne_one (congrArg (Multiplicative.toAdd (α := ZMod q)) h)⟩⟩,
    isPrimeToP_discrete_iff.mpr ⟨inferInstance, Or.inr ?_⟩⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact (Nat.coprime_primes hq.out hp.out).mpr hne

/-- Negative witness: for a prime `p`, `Multiplicative (ZMod p)` is nontrivial and is NOT
prime-to-`p`. -/
theorem not_isPrimeToP_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (Multiplicative (ZMod p)) ∧ ¬ IsPrimeToP p (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine ⟨⟨⟨1, Multiplicative.ofAdd (1 : ZMod p), fun h ↦
    zero_ne_one (congrArg (Multiplicative.toAdd (α := ZMod p)) h)⟩⟩, ?_⟩
  rw [isPrimeToP_discrete_iff]; rintro ⟨_, h0 | hcop⟩
  · exact hp.out.ne_zero h0
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.coprime_self] at hcop
    exact hp.out.ne_one hcop

/-- Positive witness at `p = 0`: `Multiplicative (ZMod 2)` is nontrivial and `IsPrimeToP 0`. -/
theorem isPrimeToP_zero_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧ IsPrimeToP 0 (Multiplicative (ZMod 2)) :=
  ⟨⟨⟨1, Multiplicative.ofAdd (1 : ZMod 2), fun h ↦
      zero_ne_one (congrArg (Multiplicative.toAdd (α := ZMod 2)) h)⟩⟩,
    isPrimeToP_zero_of_profinite _⟩
end Witnesses
end ProfiniteGrp
