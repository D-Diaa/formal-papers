module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph.NormalQuotient
public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Quasiprimitive $2$-Arc-Transitive Graph Types, Non-Bipartite Reduction, and Local Action

Foundational (under standard Lean axioms) infrastructure for Praeger's four-type O'Nan–Scott
classification of finite
quasiprimitive $2$-arc-transitive graphs, the non-bipartite normal quotient reduction, Sabidussi's
Cayley graph realization, the local neighborhood $2$-transitive permutation action, the edge
pointwise kernel, and the `Prop`-packaged statement predicates for the Praeger (1993) and
Thompson–Wielandt–Weiss (1979) theorems.

## Main declarations

- Coordinate factor subgroups & Praeger's four types: `Subgroup.coordFactorHom`,
  `Subgroup.coordFactorSubgroup`, `SimpleGraph.QuasiprimitiveArcType`,
  `SimpleGraph.HasQuasiprimitiveArcType`, `SimpleGraph.isPreprimitive_of_isHolomorphAffine`,
  `SimpleGraph.isQuasiPreprimitive_of_isHolomorphAffine`,
  `SimpleGraph.HasQuasiprimitiveArcType.isQuasiPreprimitive`,
  `SimpleGraph.eq_of_hasQuasiprimitiveArcType`.
- Non-bipartite reduction & Sabidussi's theorem:
  `SimpleGraph.not_isBipartite_of_isQuasiPreprimitive`,
  `SimpleGraph.not_isBipartite_normalQuotient_of_not_isBipartite`,
  `SimpleGraph.exists_normalQuotient_isQuasiPreprimitive_of_not_isBipartite`,
  `SimpleGraph.mulCayleyIsoOfRegular`.
- Local neighborhood action, edge kernel & statement predicates:
  `SimpleGraph.localNeighborPermHom`, `SimpleGraph.ker_localNeighborPermHom`,
  `SimpleGraph.localNeighborGroup`, `SimpleGraph.isMultiplyPretransitive_two_localNeighborGroup`,
  `SimpleGraph.edgePointwiseKernel`, `SimpleGraph.mem_edgePointwiseKernel_iff_of_adj`,
  `SimpleGraph.edgePointwiseKernel_le_inf_stabilizer`,
  `SimpleGraph.normal_edgePointwiseKernel_subgroupOf`,
  `SimpleGraph.PraegerQuasiprimitiveTwoArcStatement`,
  `SimpleGraph.WeissTwoArcEdgeKernelStatement`.
-/

@[expose] public section

/-! ### 1. Coordinate factor subgroups and Praeger's four quasiprimitive arc types -/

namespace Subgroup

section CoordFactors

variable {G T : Type*} [Group G] [Group T] {N : Subgroup G} {ℓ : ℕ}

/-- Canonical coordinate injection $T \to^* G$ along an isomorphism
$e : N \simeq^* (\mathrm{Fin}(\ell) \to T)$. -/
def coordFactorHom (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) : T →* G where
  toFun t := (e.symm (fun j ↦ if j = i then t else 1) : G)
  map_one' := by
    have h1 : (fun j : Fin ℓ ↦ if j = i then (1 : T) else 1) = 1 := funext fun _ ↦ ite_self _
    simp only [h1, map_one, OneMemClass.coe_one]
  map_mul' a b := by
    have hm : (fun j : Fin ℓ ↦ if j = i then a * b else 1) =
        (fun j ↦ if j = i then a else 1) * (fun j ↦ if j = i then b else 1) := funext fun _ ↦ by
      simp only [Pi.mul_apply]; split_ifs <;> simp
    simp only [hm, map_mul, Subgroup.coe_mul]

/-- Definitional equality unfolding `Subgroup.coordFactorHom`. -/
theorem coordFactorHom_def (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    (coordFactorHom e i : T → G) = fun t ↦ (e.symm (fun j ↦ if j = i then t else 1) : G) := rfl

/-- Evaluation of `Subgroup.coordFactorHom e i t` in $G$. -/
@[simp, grind =]
lemma coordFactorHom_apply (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) (t : T) :
    coordFactorHom e i t = (e.symm (fun j ↦ if j = i then t else 1) : G) := rfl

/-- The coordinate injection `Subgroup.coordFactorHom` is injective. -/
theorem coordFactorHom_injective (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    Function.Injective (coordFactorHom e i) := fun _ _ h ↦ by
  simpa only [↓reduceIte] using congrFun (e.symm.injective (Subtype.ext h)) i

/-- The $i$-th coordinate factor subgroup $T_i \le G$ for
$e : N \simeq^* (\mathrm{Fin}(\ell) \to T)$. -/
def coordFactorSubgroup (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) : Subgroup G :=
  (coordFactorHom e i).range

/-- Definitional equality unfolding `Subgroup.coordFactorSubgroup`. -/
theorem coordFactorSubgroup_def (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    coordFactorSubgroup e i = (coordFactorHom e i).range := rfl

/-- Membership characterization for `Subgroup.coordFactorSubgroup`. -/
@[simp, grind =]
lemma mem_coordFactorSubgroup_iff (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) {g : G} :
    g ∈ coordFactorSubgroup e i ↔ ∃ t : T, coordFactorHom e i t = g := Iff.rfl

/-- Every coordinate factor subgroup lies inside $N$. -/
theorem coordFactorSubgroup_le (e : N ≃* (Fin ℓ → T)) (i : Fin ℓ) :
    coordFactorSubgroup e i ≤ N := by
  rintro _ ⟨_, rfl⟩; exact (e.symm _).2

end CoordFactors

end Subgroup

namespace SimpleGraph

/-- Praeger's four O'Nan–Scott quasiprimitive types ($\mathrm{HA}$, $\mathrm{AS}$, $\mathrm{TW}$,
$\mathrm{PA}$) for finite connected $2$-arc-transitive graphs. -/
inductive QuasiprimitiveArcType : Type
  /-- Holomorph affine ($\mathrm{HA}$): regular elementary abelian minimal normal socle. -/
  | holomorphAffine
  /-- Almost simple ($\mathrm{AS}$): unique minimal normal subgroup nonabelian simple. -/
  | almostSimple
  /-- Twisted wreath ($\mathrm{TW}$): regular compound nonabelian simple socle $T^\ell$. -/
  | twistedWreath
  /-- Product action ($\mathrm{PA}$): non-regular compound socle $T^\ell$ in
  $H \wr \mathrm{Sym}(\ell)$ acting via a $G$-equivariant surjection onto $\Delta^\ell$. -/
  | productAction
  deriving DecidableEq

namespace QuasiprimitiveArcType

/-- `QuasiprimitiveArcType` is nontrivial (`holomorphAffine ≠ almostSimple`). -/
instance instNontrivial : Nontrivial QuasiprimitiveArcType :=
  ⟨.holomorphAffine, .almostSimple, by decide⟩

end QuasiprimitiveArcType

/-- Predicate asserting that $(G, \Omega)$ is a faithful quasiprimitive permutation group of the
specified Praeger `QuasiprimitiveArcType` ($\mathrm{HA}$, $\mathrm{AS}$, $\mathrm{TW}$, or
$\mathrm{PA}$), built directly on `MulAction.IsHolomorphAffine`,
`MulAction.IsAlmostSimplePrimitive`, `TwistedWreathProduct`, and `TauCeti.WreathProduct`. -/
def HasQuasiprimitiveArcType (t : QuasiprimitiveArcType) (G Ω : Type*) [Group G]
    [MulAction G Ω] : Prop :=
  match t with
  | .holomorphAffine => MulAction.IsHolomorphAffine G Ω
  | .almostSimple =>
      Nontrivial Ω ∧ FaithfulSMul G Ω ∧ MulAction.IsQuasiPreprimitive G Ω ∧ Group.IsAlmostSimple G
  | .twistedWreath =>
      Nontrivial Ω ∧ FaithfulSMul G Ω ∧ MulAction.IsQuasiPreprimitive G Ω ∧
        PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
        MulAction.IsRegular (Subgroup.socle G) Ω ∧
        ∃ (ℓ : ℕ) (T : Subgroup G) (e : Subgroup.socle G ≃* (Fin ℓ → T))
          (act : G →* Equiv.Perm (Fin ℓ)),
          2 ≤ ℓ ∧ Group.IsNonabelianSimple T ∧ Nat.card Ω = Nat.card T ^ ℓ ∧
          MulAction.IsPretransitive act.range (Fin ℓ) ∧
          (∀ (g : G) (i : Fin ℓ),
            (Subgroup.coordFactorSubgroup e i).map (MulAut.conj g).toMonoidHom =
              Subgroup.coordFactorSubgroup e (act g i)) ∧
          ∃ (P : Subgroup G) (Q : Subgroup P) (i₀ : Fin ℓ) (φ : Q →* MulAut T),
            MulAction.IsPretransitive (act.comp P.subtype).range (Fin ℓ) ∧
            (∀ p : P, p ∈ Q ↔ act p.1 i₀ = i₀) ∧
            MulAction.IsPermActionEquiv G Ω (TwistedWreathProduct φ) (twistedWreathBase φ)
  | .productAction =>
      Nontrivial Ω ∧ FaithfulSMul G Ω ∧ MulAction.IsQuasiPreprimitive G Ω ∧
        PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
        ¬ MulAction.IsRegular (Subgroup.socle G) Ω ∧
        ∃ (ℓ d : ℕ) (T : Subgroup G) (e : Subgroup.socle G ≃* (Fin ℓ → T))
          (act : G →* Equiv.Perm (Fin ℓ)) (H : Subgroup (Equiv.Perm (Fin d)))
          (G' : Subgroup (TauCeti.WreathProduct H (Fin ℓ))),
          2 ≤ ℓ ∧ 5 ≤ d ∧ Group.IsNonabelianSimple T ∧
          MulAction.IsPretransitive act.range (Fin ℓ) ∧
          (∀ (g : G) (i : Fin ℓ),
            (Subgroup.coordFactorSubgroup e i).map (MulAut.conj g).toMonoidHom =
              Subgroup.coordFactorSubgroup e (act g i)) ∧
          MulAction.IsPreprimitive H (Fin d) ∧ MulAction.IsAlmostSimplePrimitive H (Fin d) ∧
          Nonempty (Subgroup.socle H ≃* T) ∧
          ∃ (eG : G ≃* G') (pV : Ω → (Fin ℓ → Fin d)),
            Function.Surjective pV ∧ (∀ (g : G) (v : Ω), pV (g • v) = eG g • pV v) ∧
            ∀ g : G, g ∈ Subgroup.socle G ↔
              (eG g).1.right = 1 ∧ ∀ i : Fin ℓ, (eG g).1.left i ∈ Subgroup.socle H

section HasQuasiprimitiveArcTypeAPI

variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- Reduction of `HasQuasiprimitiveArcType .holomorphAffine G Ω` to
`MulAction.IsHolomorphAffine G Ω`. -/
@[simp, grind =]
lemma hasQuasiprimitiveArcType_holomorphAffine_iff :
    HasQuasiprimitiveArcType .holomorphAffine G Ω ↔ MulAction.IsHolomorphAffine G Ω := Iff.rfl

/-- Characterization of `HasQuasiprimitiveArcType .almostSimple G Ω`. -/
@[simp, grind =]
lemma hasQuasiprimitiveArcType_almostSimple_iff :
    HasQuasiprimitiveArcType .almostSimple G Ω ↔
      Nontrivial Ω ∧ FaithfulSMul G Ω ∧ MulAction.IsQuasiPreprimitive G Ω ∧
        Group.IsAlmostSimple G := Iff.rfl

/-- Unfolding of `HasQuasiprimitiveArcType .twistedWreath G Ω`. -/
@[grind =]
lemma hasQuasiprimitiveArcType_twistedWreath_iff :
    HasQuasiprimitiveArcType .twistedWreath G Ω ↔
      Nontrivial Ω ∧ FaithfulSMul G Ω ∧ MulAction.IsQuasiPreprimitive G Ω ∧
        PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
        MulAction.IsRegular (Subgroup.socle G) Ω ∧
        ∃ (ℓ : ℕ) (T : Subgroup G) (e : Subgroup.socle G ≃* (Fin ℓ → T))
          (act : G →* Equiv.Perm (Fin ℓ)),
          2 ≤ ℓ ∧ Group.IsNonabelianSimple T ∧ Nat.card Ω = Nat.card T ^ ℓ ∧
          MulAction.IsPretransitive act.range (Fin ℓ) ∧
          (∀ (g : G) (i : Fin ℓ),
            (Subgroup.coordFactorSubgroup e i).map (MulAut.conj g).toMonoidHom =
              Subgroup.coordFactorSubgroup e (act g i)) ∧
          ∃ (P : Subgroup G) (Q : Subgroup P) (i₀ : Fin ℓ) (φ : Q →* MulAut T),
            MulAction.IsPretransitive (act.comp P.subtype).range (Fin ℓ) ∧
            (∀ p : P, p ∈ Q ↔ act p.1 i₀ = i₀) ∧
            MulAction.IsPermActionEquiv G Ω (TwistedWreathProduct φ) (twistedWreathBase φ) :=
  Iff.rfl

/-- Unfolding of `HasQuasiprimitiveArcType .productAction G Ω`. -/
@[grind =]
lemma hasQuasiprimitiveArcType_productAction_iff :
    HasQuasiprimitiveArcType .productAction G Ω ↔
      Nontrivial Ω ∧ FaithfulSMul G Ω ∧ MulAction.IsQuasiPreprimitive G Ω ∧
        PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
        ¬ MulAction.IsRegular (Subgroup.socle G) Ω ∧
        ∃ (ℓ d : ℕ) (T : Subgroup G) (e : Subgroup.socle G ≃* (Fin ℓ → T))
          (act : G →* Equiv.Perm (Fin ℓ)) (H : Subgroup (Equiv.Perm (Fin d)))
          (G' : Subgroup (TauCeti.WreathProduct H (Fin ℓ))),
          2 ≤ ℓ ∧ 5 ≤ d ∧ Group.IsNonabelianSimple T ∧
          MulAction.IsPretransitive act.range (Fin ℓ) ∧
          (∀ (g : G) (i : Fin ℓ),
            (Subgroup.coordFactorSubgroup e i).map (MulAut.conj g).toMonoidHom =
              Subgroup.coordFactorSubgroup e (act g i)) ∧
          MulAction.IsPreprimitive H (Fin d) ∧ MulAction.IsAlmostSimplePrimitive H (Fin d) ∧
          Nonempty (Subgroup.socle H ≃* T) ∧
          ∃ (eG : G ≃* G') (pV : Ω → (Fin ℓ → Fin d)),
            Function.Surjective pV ∧ (∀ (g : G) (v : Ω), pV (g • v) = eG g • pV v) ∧
            ∀ g : G, g ∈ Subgroup.socle G ↔
              (eG g).1.right = 1 ∧ ∀ i : Fin ℓ, (eG g).1.left i ∈ Subgroup.socle H := Iff.rfl

end HasQuasiprimitiveArcTypeAPI

private lemma semidirectSubgroup_smul_apply {R W : Type*} [Semiring R] [AddCommGroup W]
    [Module R W] {G₀ : Subgroup (LinearMap.GeneralLinearGroup R W)}
    (h : AffineGeneralLinearGroup.semidirectSubgroup G₀) (x : W) :
    h • x = h.1.translation + h.1.linear • x := rfl

private lemma mem_subM_iff_aux (R W : Type*) [Semiring R] [AddCommGroup W] [Module R W]
    {P : W → Prop} {h0 : P 0} {hadd : ∀ {a b}, P a → P b → P (a + b)}
    {hsmul : ∀ (c : R) {w}, P w → P (c • w)} {w : W} :
    w ∈ (Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk {w | P w} hadd) h0) hsmul) ↔ P w :=
  Iff.rfl

/-- Every group action of holomorph affine type `MulAction.IsHolomorphAffine G Ω` is preprimitive
(hence quasiprimitive). -/
theorem isPreprimitive_of_isHolomorphAffine {G Ω : Type*} [Group G] [MulAction G Ω]
    (hHA : MulAction.IsHolomorphAffine G Ω) : MulAction.IsPreprimitive G Ω := by
  obtain ⟨_, _, _, p, k, hp, _, _, _, G₀, hIrr, eG, eV, hsmul⟩ := hHA
  have : Fact p.Prime := ⟨hp⟩
  let W₀ := Fin k → ZMod p; let H := AffineGeneralLinearGroup.semidirectSubgroup G₀
  have : Nontrivial Ω := eV.nontrivial_congr.mpr hIrr.1
  have htrG : MulAction.IsPretransitive G Ω := ⟨fun x y ↦ ⟨eG.symm ⟨⟨eV y - eV x, 1⟩, G₀.one_mem⟩,
    eV.injective (by
      rw [hsmul, eG.apply_symm_apply, semidirectSubgroup_smul_apply, one_smul, sub_add_cancel])⟩⟩
  let v₀ : Ω := eV.symm 0
  rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer G v₀]; refine ⟨htrG, ?_⟩
  have hstab : (MulAction.stabilizer G v₀).map eG.toMonoidHom =
      MulAction.stabilizer H (0 : W₀) := by
    ext h; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff]
    refine ⟨fun ⟨g, hg, hgh⟩ ↦ ?_, fun hh ↦ ⟨eG.symm h, eV.injective ?_, eG.apply_symm_apply h⟩⟩
    · subst hgh; have h1 := congrArg eV hg; rwa [hsmul, eV.apply_symm_apply] at h1
    · rw [hsmul, eG.apply_symm_apply, eV.apply_symm_apply, hh]
  have hcoatH : IsCoatom (MulAction.stabilizer H (0 : W₀)) := by
    refine ⟨fun htop ↦ ?_, fun K hlt ↦ ?_⟩
    · have := hIrr.1; obtain ⟨w, hw⟩ := exists_ne (0 : W₀)
      have hm : (⟨⟨w, 1⟩, G₀.one_mem⟩ : H) ∈ MulAction.stabilizer H (0 : W₀) :=
        htop ▸ Subgroup.mem_top _
      rw [MulAction.mem_stabilizer_iff, semidirectSubgroup_smul_apply, smul_zero, add_zero] at hm
      exact hw hm
    · have hle := hlt.le; obtain ⟨k₀, hk₀K, hk₀n⟩ := Set.not_subset.mp hlt.not_ge
      let mkT (w : W₀) : H := ⟨⟨w, 1⟩, G₀.one_mem⟩
      let mkL {g₀} (hg₀ : g₀ ∈ G₀) : H := ⟨⟨0, g₀⟩, hg₀⟩
      have hL0 : ∀ {g₀} (hg₀ : g₀ ∈ G₀), mkL hg₀ ∈ MulAction.stabilizer H (0 : W₀) := fun _ ↦ by
        rw [MulAction.mem_stabilizer_iff, semidirectSubgroup_smul_apply, smul_zero, add_zero]
      have hadd : ∀ u v : W₀, mkT u ∈ K → mkT v ∈ K → mkT (u + v) ∈ K := fun u v hu hv ↦ by
        have heq : mkT (u + v) = mkT u * mkT v := Subtype.ext (AffineGeneralLinearGroup.ext
          (by simp only [mkT, Subgroup.coe_mul, AffineGeneralLinearGroup.mul_translation, one_smul])
          (one_mul 1).symm)
        exact heq ▸ K.mul_mem hu hv
      have hnsmul : ∀ (n : ℕ) (w : W₀), mkT w ∈ K → mkT (n • w) ∈ K := fun n ↦ by
        induction n with
        | zero => intro _ _; simp only [zero_smul]; exact K.one_mem
        | succ _ ih => intro w hw; rw [succ_nsmul]; exact hadd _ _ (ih w hw) hw
      let subM : Submodule (ZMod p) W₀ :=
        { carrier := {w : W₀ | mkT w ∈ K}, zero_mem' := K.one_mem
          add_mem' := fun {u v} hu hv ↦ hadd u v hu hv
          smul_mem' := fun c {w} hw ↦ by
            have hc : c • w = c.val • w := funext fun j ↦ by
              rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
            rw [Set.mem_ofPred_eq, hc]; exact hnsmul c.val w hw }
      have hinv : ∀ g₀ ∈ G₀, ∀ w ∈ subM, g₀ • w ∈ subM := fun g₀ hg₀ w hw ↦ by
        have heq : mkT (g₀ • w) = mkL hg₀ * mkT w * (mkL hg₀)⁻¹ := Subtype.ext <|
          AffineGeneralLinearGroup.ext (by simp only [mkT, mkL, Subgroup.coe_mul, Subgroup.coe_inv,
              AffineGeneralLinearGroup.mul_translation, AffineGeneralLinearGroup.inv_translation,
              AffineGeneralLinearGroup.mul_linear, smul_zero, neg_zero, add_zero, zero_add])
            (by simp only [mkT, mkL, Subgroup.coe_mul, Subgroup.coe_inv,
              AffineGeneralLinearGroup.mul_linear, AffineGeneralLinearGroup.inv_linear, mul_one,
              mul_inv_cancel])
        rw [mem_subM_iff_aux (ZMod p) W₀, heq]
        exact K.mul_mem (K.mul_mem (hle (hL0 hg₀)) hw) (K.inv_mem (hle (hL0 hg₀)))
      have hne_bot : subM ≠ ⊥ := fun hbot ↦ by
        have heq : mkT k₀.1.translation = k₀ * mkL (G₀.inv_mem k₀.2) := Subtype.ext <|
          AffineGeneralLinearGroup.ext (by simp only [mkT, mkL, Subgroup.coe_mul,
            AffineGeneralLinearGroup.mul_translation, smul_zero, add_zero])
            (mul_inv_cancel k₀.1.linear).symm
        have hmemM : k₀.1.translation ∈ subM := by
          rw [mem_subM_iff_aux (ZMod p) W₀, heq]; exact K.mul_mem hk₀K (hle (hL0 _))
        rw [hbot] at hmemM; have hw0 := (Submodule.mem_bot (ZMod p)).mp hmemM
        exact hk₀n (by
          rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, semidirectSubgroup_smul_apply,
            hw0, smul_zero, add_zero])
      have htop : subM = ⊤ := (hIrr.2 subM hinv).resolve_left hne_bot
      refine eq_top_iff.mpr fun h _ ↦ ?_
      have heq : h = mkT h.1.translation * mkL h.2 := Subtype.ext (AffineGeneralLinearGroup.ext
        (by simp only [mkT, mkL, Subgroup.coe_mul, AffineGeneralLinearGroup.mul_translation,
          smul_zero, add_zero]) (one_mul h.1.linear).symm)
      have htr_mem : mkT h.1.translation ∈ K :=
        (mem_subM_iff_aux (ZMod p) W₀).mp (htop ▸ (Submodule.mem_top : h.1.translation ∈ ⊤))
      exact heq ▸ K.mul_mem htr_mem (hle (hL0 h.2))
  refine ⟨fun htop ↦ hcoatH.1
    (hstab ▸ htop ▸ Subgroup.map_top_of_surjective _ eG.surjective), fun K hlt ↦ ?_⟩
  have hlt' : MulAction.stabilizer H (0 : W₀) < K.map eG.toMonoidHom := by
    rw [← hstab]; refine lt_of_le_of_ne (Subgroup.map_mono hlt.le) fun hEq ↦ hlt.ne ?_
    ext g; exact ⟨fun hg ↦ hlt.le hg, fun hg ↦ by
      have hm : eG g ∈ K.map eG.toMonoidHom := ⟨g, hg, rfl⟩
      rw [← hEq] at hm; obtain ⟨x, hx, hgx⟩ := hm; exact eG.injective hgx ▸ hx⟩
  have hKtop := hcoatH.2 (K.map eG.toMonoidHom) hlt'
  ext g; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨x, hx, hgx⟩ := (hKtop ▸ Subgroup.mem_top (eG g) : eG g ∈ K.map eG.toMonoidHom)
  exact eG.injective hgx ▸ hx

/-- Every group action of holomorph affine type `MulAction.IsHolomorphAffine G Ω` is
quasiprimitive. -/
theorem isQuasiPreprimitive_of_isHolomorphAffine {G Ω : Type*} [Group G] [MulAction G Ω]
    (hHA : MulAction.IsHolomorphAffine G Ω) : MulAction.IsQuasiPreprimitive G Ω :=
  have := isPreprimitive_of_isHolomorphAffine hHA
  MulAction.IsPreprimitive.isQuasiPreprimitive

/-- Every action satisfying `HasQuasiprimitiveArcType t G Ω` is quasiprimitive. -/
theorem HasQuasiprimitiveArcType.isQuasiPreprimitive {t : QuasiprimitiveArcType} {G Ω : Type*}
    [Group G] [MulAction G Ω] (h : HasQuasiprimitiveArcType t G Ω) :
    MulAction.IsQuasiPreprimitive G Ω := by
  cases t with
  | holomorphAffine => exact isQuasiPreprimitive_of_isHolomorphAffine h
  | almostSimple => exact h.2.2.1
  | twistedWreath => exact h.2.2.1
  | productAction => exact h.2.2.1

private lemma not_comm_and_not_simple_of_finPi {S T : Type*} [Group S] [Group T] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hT : Group.IsNonabelianSimple T) (e : S ≃* (Fin ℓ → T)) :
    ¬ IsMulCommutative S ∧ ¬ IsSimpleGroup S := by
  refine ⟨fun hComm ↦ hT.not_isMulCommutative ⟨⟨fun a b ↦ by
    have hEq := hComm.is_comm.comm (e.symm (fun _ ↦ a)) (e.symm (fun _ ↦ b))
    simpa only [map_mul, MulEquiv.apply_symm_apply, Pi.mul_apply] using
      congrFun (congrArg e hEq) ⟨0, by omega⟩⟩⟩, fun hSimp ↦ ?_⟩
  have hSimpPi : IsSimpleGroup (Fin ℓ → T) := e.symm.isSimpleGroup
  let i₀ : Fin ℓ := ⟨0, by omega⟩; let i₁ : Fin ℓ := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₀, i₁]; omega)
  let K : Subgroup (Fin ℓ → T) := (Pi.evalMonoidHom (fun _ : Fin ℓ ↦ T) i₀).ker
  have : IsSimpleGroup T := hT.toIsSimpleGroup; obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have hKne : K ≠ ⊥ := fun hbot ↦ by
    have hm : (fun j : Fin ℓ ↦ if j = i₁ then t else 1) ∈ K := by
      simp only [K, MonoidHom.mem_ker, Pi.evalMonoidHom_apply, hne01, ↓reduceIte]
    rw [hbot, Subgroup.mem_bot] at hm
    exact ht (by simpa only [↓reduceIte, Pi.one_apply] using congrFun hm i₁)
  have hKntop : K ≠ ⊤ := fun htop ↦ ht (by
    have hm : (fun j : Fin ℓ ↦ if j = i₀ then t else 1) ∈ K := htop ▸ Subgroup.mem_top _
    simpa only [K, MonoidHom.mem_ker, Pi.evalMonoidHom_apply, ↓reduceIte] using hm)
  have : K.Normal := MonoidHom.normal_ker _
  exact hKntop ((hSimpPi.eq_bot_or_eq_top_of_normal K).resolve_left hKne)

/-- **Under standard Lean axioms, mutual exclusivity**: a group action $(G, \Omega)$ belongs to at
most one
`SimpleGraph.QuasiprimitiveArcType`. -/
theorem eq_of_hasQuasiprimitiveArcType {t₁ t₂ : QuasiprimitiveArcType} {G Ω : Type*}
    [Group G] [MulAction G Ω] (h₁ : HasQuasiprimitiveArcType t₁ G Ω)
    (h₂ : HasQuasiprimitiveArcType t₂ G Ω) : t₁ = t₂ := by
  have hAS : HasQuasiprimitiveArcType .almostSimple G Ω →
      Group.IsNonabelianSimple (Subgroup.socle G) := fun h ↦
    (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp h.2.2.2).isNonabelianSimple
  have hcomp : ∀ {t}, (t = .twistedWreath ∨ t = .productAction) → HasQuasiprimitiveArcType t G Ω →
      ¬ IsMulCommutative (Subgroup.socle G) ∧ ¬ IsSimpleGroup (Subgroup.socle G) := by
    rintro t (rfl | rfl) ht
    · obtain ⟨_, _, _, _, _, _, ℓ, T, e, _, hℓ, hT, _⟩ := ht
      exact not_comm_and_not_simple_of_finPi hℓ hT e
    · obtain ⟨_, _, _, _, _, _, ℓ, _, T, e, _, _, _, hℓ, _, hT, _⟩ := ht
      exact not_comm_and_not_simple_of_finPi hℓ hT e
  cases t₁ <;> cases t₂ <;> try rfl
  all_goals first
    | exact False.elim ((hAS h₂).not_isMulCommutative h₁.2.1)
    | exact False.elim ((hAS h₁).not_isMulCommutative h₂.2.1)
    | exact False.elim ((hcomp (by decide) h₂).1 h₁.2.1)
    | exact False.elim ((hcomp (by decide) h₁).1 h₂.2.1)
    | exact False.elim ((hcomp (by decide) h₂).2 (hAS h₁).toIsSimpleGroup)
    | exact False.elim ((hcomp (by decide) h₁).2 (hAS h₂).toIsSimpleGroup)
    | exact False.elim (h₂.2.2.2.2.2.1 h₁.2.2.2.2.2.1)
    | exact False.elim (h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1)

/-! ### 2. Non-bipartite normal quotient reduction and Sabidussi's Cayley graph theorem -/

private lemma zmod2_ne_iff_eq_add_one_aux (a b : ZMod 2) : a ≠ b ↔ b = a + 1 := by
  revert a b; decide

private lemma autSubgroup_apply_eq_smul {V : Type*} {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}
    (g : G) (v : V) : g.1 v = g • v := rfl

/-- No connected simple graph on $|V| \ge 3$ vertices with faithful `MulAction.IsQuasiPreprimitive
G V` is bipartite. -/
theorem not_isBipartite_of_isQuasiPreprimitive {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (hcard : 3 ≤ Nat.card V) {G : Subgroup (Γ ≃g Γ)}
    [hQ : MulAction.IsQuasiPreprimitive G V] : ¬ Γ.IsBipartite := by
  rintro ⟨c⟩; let c₂ : V → ZMod 2 := c; obtain ⟨v₀⟩ := hconn.nonempty
  have hwalk : ∀ (φ : Γ ≃g Γ) (v : V), c₂ (φ v) - c₂ v = c₂ (φ v₀) - c₂ v₀ := fun φ v ↦ by
    obtain ⟨p⟩ := hconn.preconnected v₀ v; induction p with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      have h1 : c₂ y = c₂ x + 1 := (zmod2_ne_iff_eq_add_one_aux _ _).mp (c.valid hxy)
      have h2 : c₂ (φ y) = c₂ (φ x) + 1 :=
        (zmod2_ne_iff_eq_add_one_aux _ _).mp (c.valid (φ.map_rel_iff.mpr hxy))
      exact ih.trans (by rw [h1, h2]; ring)
  let χ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (c₂ (g • v₀) - c₂ v₀)
      map_one' := by simp only [one_smul, sub_self, ofAdd_zero]
      map_mul' := fun g₁ g₂ ↦ by
        rw [← ofAdd_add]; apply congrArg Multiplicative.ofAdd; have h := hwalk g₁.1 (g₂ • v₀)
        rw [autSubgroup_apply_eq_smul, ← mul_smul, autSubgroup_apply_eq_smul] at h
        linear_combination h }
  have hker_ne : χ.ker ≠ ⊥ := fun hbot ↦ by
    have hinj := (MonoidHom.ker_eq_bot_iff χ).mp hbot
    have : Finite G := Finite.of_injective χ hinj
    have hG_le := (Nat.card_le_card_of_injective χ hinj).trans
      (by rw [Nat.card_eq_fintype_card]; decide : Nat.card (Multiplicative (ZMod 2)) ≤ 2)
    have hV_le : Nat.card V ≤ Nat.card G :=
      Nat.card_le_card_of_surjective (fun g : G ↦ g • v₀) (MulAction.exists_smul_eq G v₀)
    omega
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have htrK :=
    ((MulAction.isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G V).mp hQ).2
      χ.ker (MonoidHom.normal_ker χ) hker_ne
  obtain ⟨u, hu⟩ := exists_ne v₀
  obtain ⟨p⟩ := hconn.preconnected v₀ u; cases p with
  | nil => exact hu rfl
  | @cons _ w _ hadj _ =>
    obtain ⟨⟨k, hk⟩, hkw⟩ := htrK.exists_smul_eq v₀ w
    have hk0 : c₂ (k • v₀) - c₂ v₀ = 0 := Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hk)
    exact c.valid hadj (sub_eq_zero.mp (hkw ▸ hk0)).symm

/-- If $N \trianglelefteq G \le (\Gamma \simeq_g \Gamma)$ has $|V / N| \ge 3$ on a finite connected
non-bipartite $(G, s)$-arc-transitive graph $\Gamma$, then $\Gamma_N$ is non-bipartite. -/
theorem not_isBipartite_normalQuotient_of_not_isBipartite {V : Type*} [Finite V]
    {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (hconn : Γ.Connected)
    (hnb : ¬ Γ.IsBipartite) (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) :
    ¬ (Γ.normalQuotient N).IsBipartite := fun ⟨c⟩ ↦
  hnb ⟨SimpleGraph.Coloring.mk (fun v ↦ c ⟦v⟧) fun {_ _} hadj ↦ c.valid <|
    Γ.normalQuotient_adj_mk_of_adj N hadj fun hEq ↦
      Γ.not_adj_of_orbitRelQuotient_eq hconn hG N hcard hEq hadj⟩

attribute [local instance] SimpleGraph.normalQuotientLocallyFinite

/-- **Praeger's Non-Bipartite Normal Quotient Reduction (under standard Lean axioms)**: every
finite connected
non-bipartite $d$-regular ($d \ge 3$) $(G, s)$-arc-transitive graph ($s \ge 2$) admits a normal
subgroup $N \trianglelefteq G$ with $|V / N| \ge 3$ whose normal quotient $\Gamma_N$ is connected,
non-bipartite, $d$-regular, and $(G / N, s)$-arc-transitive with $G / N$ acting faithfully and
quasiprimitively on $V / N$. -/
theorem exists_normalQuotient_isQuasiPreprimitive_of_not_isBipartite {V : Type*} [Finite V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {d s : ℕ} (hd : 3 ≤ d)
    (hs : 2 ≤ s) (hconn : Γ.Connected) (hnb : ¬ Γ.IsBipartite) (hreg : Γ.IsRegularOfDegree d)
    (hG : Γ.IsGroupSArcTransitive G s) :
    ∃ (N : Subgroup G) (_ : N.Normal),
      3 ≤ Nat.card (MulAction.orbitRel.Quotient N V) ∧ Γ.normalQuotientActionKer N = N ∧
      (Γ.normalQuotient N).Connected ∧ ¬ (Γ.normalQuotient N).IsBipartite ∧
      (Γ.normalQuotient N).IsRegularOfDegree d ∧
      (Γ.normalQuotient N).IsGroupSArcTransitive (Γ.normalQuotientAutSubgroup N) s ∧
      MulAction.IsQuasiPreprimitive (Γ.normalQuotientAutSubgroup N)
        (MulAction.orbitRel.Quotient N V) := by
  obtain ⟨⟨N, hmax⟩, hall⟩ :=
    Γ.exists_normalQuotient_quasiprimitive_or_bipartite hd hs hconn hreg hG
  have hNN : N.Normal := hmax.prop.1
  obtain ⟨hcard, hker, hconnN, hregN, hGN, _, hQ | ⟨hbip, _⟩⟩ := hall N hmax
  · exact ⟨N, hNN, hcard, hker, hconnN,
      not_isBipartite_normalQuotient_of_not_isBipartite hconn hnb hG N hcard, hregN, hGN, hQ⟩
  · exact False.elim
      (not_isBipartite_normalQuotient_of_not_isBipartite hconn hnb hG N hcard hbip)

/-- **Sabidussi's Theorem**: any simple graph $\Gamma$ admitting a regular automorphism subgroup
$R \le (\Gamma \simeq_g \Gamma)$ with $e : R \simeq^* E$ and basepoint $v_0 \in V$ is isomorphic
to the Cayley graph `SimpleGraph.mulCayley` on $E$ with connection set
$\{x \in E \mid \Gamma.\mathrm{Adj}\; v_0\; (e^{-1}(x) \cdot v_0)\}$. -/
noncomputable def mulCayleyIsoOfRegular {V E : Type*} [Group E] {Γ : SimpleGraph V}
    {R : Subgroup (Γ ≃g Γ)} (hReg : MulAction.IsRegular R V) (e : R ≃* E) (v₀ : V) :
    mulCayley {x : E | Γ.Adj v₀ ((e.symm x : R) • v₀)} ≃g Γ where
  toEquiv := e.symm.toEquiv.trans (hReg.orbitEquiv v₀)
  map_rel_iff' := by
    intro a b; let S : Set E := {x : E | Γ.Adj v₀ ((e.symm x : R) • v₀)}
    simp only [Equiv.trans_apply, MulAction.IsRegular.orbitEquiv_apply, mulCayley_adj]
    have hshift : ∀ x y : E,
        Γ.Adj ((e.symm x : R) • v₀) ((e.symm y : R) • v₀) ↔ x⁻¹ * y ∈ S := fun x y ↦ by
      have h1 : Γ.Adj (((e.symm x)⁻¹ : R) • ((e.symm x : R) • v₀))
          (((e.symm x)⁻¹ : R) • ((e.symm y : R) • v₀)) ↔
          Γ.Adj ((e.symm x : R) • v₀) ((e.symm y : R) • v₀) := ((e.symm x)⁻¹ : R).1.map_rel_iff
      have h2 : (((e.symm x)⁻¹ : R) • ((e.symm x : R) • v₀)) = v₀ := inv_smul_smul _ _
      have h3 : (((e.symm x)⁻¹ : R) • ((e.symm y : R) • v₀)) =
          (e.symm (x⁻¹ * y) : R) • v₀ := by rw [← mul_smul, map_mul, map_inv]
      exact h1.symm.trans (by rw [h2, h3]; rfl)
    refine ⟨fun hadj ↦ ⟨fun hEq ↦ hadj.ne (congrArg (fun x : E ↦ ((e.symm x : R) • v₀)) hEq),
      Or.inl ((hshift a b).mp hadj)⟩, fun ⟨_, hmem⟩ ↦
        hmem.elim (hshift a b).mpr fun hm ↦ ((hshift b a).mpr hm).symm⟩

/-- Definitional equality for the underlying equivalence of `SimpleGraph.mulCayleyIsoOfRegular`. -/
theorem mulCayleyIsoOfRegular_def {V E : Type*} [Group E] {Γ : SimpleGraph V}
    {R : Subgroup (Γ ≃g Γ)} (hReg : MulAction.IsRegular R V) (e : R ≃* E) (v₀ : V) :
    (mulCayleyIsoOfRegular (Γ := Γ) hReg e v₀).toEquiv =
      e.symm.toEquiv.trans (hReg.orbitEquiv v₀) := rfl

/-- Evaluation of `SimpleGraph.mulCayleyIsoOfRegular` at `x : E`. -/
@[simp, grind =]
lemma mulCayleyIsoOfRegular_apply {V E : Type*} [Group E] {Γ : SimpleGraph V}
    {R : Subgroup (Γ ≃g Γ)} (hReg : MulAction.IsRegular R V) (e : R ≃* E) (v₀ : V) (x : E) :
    mulCayleyIsoOfRegular (Γ := Γ) hReg e v₀ x = (e.symm x : R) • v₀ := rfl

/-- Evaluation of the inverse of `SimpleGraph.mulCayleyIsoOfRegular` at `v : V`. -/
@[simp, grind =]
lemma mulCayleyIsoOfRegular_symm_apply {V E : Type*} [Group E] {Γ : SimpleGraph V}
    {R : Subgroup (Γ ≃g Γ)} (hReg : MulAction.IsRegular R V) (e : R ≃* E) (v₀ v : V) :
    (mulCayleyIsoOfRegular (Γ := Γ) hReg e v₀).symm v = e ((hReg.orbitEquiv v₀).symm v) := rfl

/-! ### 3. Local neighborhood permutation action, edge kernel, and statement predicates -/

section LocalActionAndEdgeKernel

variable {V : Type*}

/-- Local permutation representation $G_v \to^* \mathrm{Perm}(\Gamma(v))$ induced by the vertex
stabilizer $G_v$ on the neighborhood $\Gamma(v)$. -/
def localNeighborPermHom (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V) :
    MulAction.stabilizer G v →* Equiv.Perm (Γ.neighborSet v) where
  toFun g :=
    { toFun := fun w ↦ ⟨g.1.1 w.1, by
        have hv : g.1.1 v = v := g.2; have hadj := g.1.1.map_rel_iff.mpr w.2; rwa [hv] at hadj⟩
      invFun := fun w ↦ ⟨(g⁻¹).1.1 w.1, by
        have hv : (g⁻¹).1.1 v = v := (MulAction.stabilizer G v).inv_mem g.2
        have hadj := (g⁻¹).1.1.map_rel_iff.mpr w.2; rwa [hv] at hadj⟩
      left_inv := fun w ↦ Subtype.ext (g.1.1.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (g.1.1.apply_symm_apply w.1) }
  map_one' := Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ rfl

/-- Definitional equality unfolding `SimpleGraph.localNeighborPermHom`. -/
theorem localNeighborPermHom_def (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V)
    (g : MulAction.stabilizer G v) (w : Γ.neighborSet v) :
    localNeighborPermHom Γ G v g w = ⟨g.1.1 w.1, by
      have hv : g.1.1 v = v := g.2; have hadj := g.1.1.map_rel_iff.mpr w.2; rwa [hv] at hadj⟩ :=
  rfl

/-- Coercion to `V` of `SimpleGraph.localNeighborPermHom Γ G v g w`. -/
@[simp, grind =]
lemma coe_localNeighborPermHom_apply (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V)
    (g : MulAction.stabilizer G v) (w : Γ.neighborSet v) :
    (localNeighborPermHom Γ G v g w : V) = g.1.1 w.1 := rfl

/-- Coercion to `V` of the inverse action `(localNeighborPermHom Γ G v g).symm w`. -/
@[simp, grind =]
lemma coe_localNeighborPermHom_symm_apply (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V)
    (g : MulAction.stabilizer G v) (w : Γ.neighborSet v) :
    ((localNeighborPermHom Γ G v g).symm w : V) = (g⁻¹).1.1 w.1 := rfl

/-- The kernel of `SimpleGraph.localNeighborPermHom Γ G v` is the $1$-ball pointwise stabilizer
$G_v^{[1]}$ inside $G_v$. -/
theorem ker_localNeighborPermHom (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V) :
    (localNeighborPermHom Γ G v).ker =
      (fixingSubgroup G (insert v (Γ.neighborSet v))).subgroupOf (MulAction.stabilizer G v) := by
  ext g; simp only [MonoidHom.mem_ker, Equiv.Perm.ext_iff, Subtype.ext_iff,
    coe_localNeighborPermHom_apply, Equiv.Perm.coe_one, id_eq, Subgroup.mem_subgroupOf,
    mem_fixingSubgroup_iff, Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
  exact ⟨fun h y hy ↦ hy.elim (fun hEq ↦ hEq ▸ g.2) (fun hadj ↦ h ⟨y, hadj⟩),
    fun h ⟨y, hadj⟩ ↦ h y (Or.inr hadj)⟩

/-- Induced local permutation group $G_v^{\Gamma(v)} \le \mathrm{Perm}(\Gamma(v))$ on the
neighborhood $\Gamma(v)$. -/
def localNeighborGroup (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V) :
    Subgroup (Equiv.Perm (Γ.neighborSet v)) :=
  (localNeighborPermHom Γ G v).range

/-- Definitional equality unfolding `SimpleGraph.localNeighborGroup`. -/
theorem localNeighborGroup_def (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v : V) :
    localNeighborGroup Γ G v = (localNeighborPermHom Γ G v).range := rfl

/-- Membership characterization for `SimpleGraph.localNeighborGroup`. -/
@[simp, grind =]
lemma mem_localNeighborGroup_iff {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)} {v : V}
    {σ : Equiv.Perm (Γ.neighborSet v)} :
    σ ∈ localNeighborGroup Γ G v ↔
      ∃ g : MulAction.stabilizer G v, localNeighborPermHom Γ G v g = σ := Iff.rfl

/-- In any $(G, 2)$-arc-transitive simple graph $\Gamma$, the induced local permutation group
$G_v^{\Gamma(v)}$ acts $2$-pretransitively on $\Gamma(v)$. -/
theorem isMultiplyPretransitive_two_localNeighborGroup {Γ : SimpleGraph V}
    {G : Subgroup (Γ ≃g Γ)} (hG : Γ.IsGroupSArcTransitive G 2) (v : V) :
    MulAction.IsMultiplyPretransitive (localNeighborGroup Γ G v) (Γ.neighborSet v) 2 := by
  rw [MulAction.is_two_pretransitive_iff]; intro w₁ w₂ u₁ u₂ hw hu
  let mk2 {a b : V} (ha : Γ.Adj a v) (hb : Γ.Adj v b) (hne : a ≠ b) : Γ.SArc 2 :=
    SArc.mk (fun i ↦ if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then v else b)
      ⟨fun i ↦ match i with | ⟨0, _⟩ => ha | ⟨1, _⟩ => hb, fun i j hij ↦ by
        have hi : (i : ℕ) = 0 := by omega
        have hj : (j : ℕ) = 2 := by omega
        simp only [hi, hj, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; exact hne⟩
  obtain ⟨g, hg⟩ := hG.2.2.2.exists_smul_eq
    (mk2 w₁.2.symm w₂.2 (Subtype.coe_ne_coe.mpr hw))
    (mk2 u₁.2.symm u₂.2 (Subtype.coe_ne_coe.mpr hu))
  have hgv : g ∈ MulAction.stabilizer G v := DFunLike.congr_fun hg 1
  exact ⟨⟨localNeighborPermHom Γ G v ⟨g, hgv⟩, ⟨⟨g, hgv⟩, rfl⟩⟩,
    Subtype.ext (DFunLike.congr_fun hg 0), Subtype.ext (DFunLike.congr_fun hg 2)⟩

/-- The **edge pointwise kernel** $G_v^{[1]} \cap G_w^{[1]} \le G$, consisting of all elements of
$G$ fixing $\{v\} \cup \Gamma(v) \cup \{w\} \cup \Gamma(w)$ pointwise. When $v \sim w$, this equals
the pointwise stabilizer of $\Gamma(v) \cup \Gamma(w)$. -/
def edgePointwiseKernel (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v w : V) : Subgroup G :=
  fixingSubgroup G (insert v (Γ.neighborSet v)) ⊓ fixingSubgroup G (insert w (Γ.neighborSet w))

/-- Definitional equality unfolding `SimpleGraph.edgePointwiseKernel`. -/
theorem edgePointwiseKernel_def (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (v w : V) :
    edgePointwiseKernel Γ G v w =
      fixingSubgroup G (insert v (Γ.neighborSet v)) ⊓
        fixingSubgroup G (insert w (Γ.neighborSet w)) := rfl

/-- Membership characterization for `SimpleGraph.edgePointwiseKernel`. -/
@[simp, grind =]
lemma mem_edgePointwiseKernel_iff {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)} {v w : V} {g : G} :
    g ∈ edgePointwiseKernel Γ G v w ↔
      (g • v = v ∧ ∀ u : V, Γ.Adj v u → g • u = u) ∧
      (g • w = w ∧ ∀ u : V, Γ.Adj w u → g • u = u) := by
  simp only [edgePointwiseKernel, Subgroup.mem_inf, mem_fixingSubgroup_iff, Set.mem_insert_iff,
    SimpleGraph.mem_neighborSet, forall_eq_or_imp]

/-- For adjacent vertices $v \sim w$, an element of $G$ lies in `SimpleGraph.edgePointwiseKernel`
iff it fixes $\Gamma(v) \cup \Gamma(w)$ pointwise. -/
theorem mem_edgePointwiseKernel_iff_of_adj {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}
    {v w : V} (hadj : Γ.Adj v w) {g : G} :
    g ∈ edgePointwiseKernel Γ G v w ↔ ∀ u ∈ Γ.neighborSet v ∪ Γ.neighborSet w, g • u = u := by
  rw [mem_edgePointwiseKernel_iff]
  refine ⟨fun ⟨⟨_, hv⟩, ⟨_, hw⟩⟩ u hu ↦ hu.elim (hv u) (hw u), fun h ↦
    ⟨⟨h v (Or.inr hadj.symm), fun u hu ↦ h u (Or.inl hu)⟩,
      ⟨h w (Or.inl hadj), fun u hu ↦ h u (Or.inr hu)⟩⟩⟩

/-- `SimpleGraph.edgePointwiseKernel Γ G v w` is contained in the edge stabilizer $G_v \cap G_w$. -/
theorem edgePointwiseKernel_le_inf_stabilizer (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ))
    (v w : V) :
    edgePointwiseKernel Γ G v w ≤ MulAction.stabilizer G v ⊓ MulAction.stabilizer G w :=
  fun _ hg ↦ let ⟨⟨hv, _⟩, ⟨hw, _⟩⟩ := mem_edgePointwiseKernel_iff.mp hg; ⟨hv, hw⟩

/-- `SimpleGraph.edgePointwiseKernel Γ G v w` is a normal subgroup of the edge stabilizer
$G_v \cap G_w$. -/
theorem normal_edgePointwiseKernel_subgroupOf (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ))
    (v w : V) :
    ((edgePointwiseKernel Γ G v w).subgroupOf
      (MulAction.stabilizer G v ⊓ MulAction.stabilizer G w)).Normal := by
  refine ⟨fun k hk h ↦ ?_⟩
  rw [Subgroup.mem_subgroupOf, mem_edgePointwiseKernel_iff] at hk ⊢
  have h1 : ∀ {z : V}, (h : G) • z = z →
      ((k : G) • z = z ∧ ∀ u, Γ.Adj z u → (k : G) • u = u) →
      ((h * k * h⁻¹).1 • z = z ∧ ∀ u, Γ.Adj z u → (h * k * h⁻¹).1 • u = u) := by
    intro z hz ⟨hkz, hku⟩
    have hinvz : (h⁻¹ : G) • z = z := by rw [inv_smul_eq_iff]; exact hz.symm
    refine ⟨by simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hinvz, hkz, hz],
      fun u hu ↦ ?_⟩
    have hadj' : Γ.Adj z ((h⁻¹ : G) • u) := by
      have := (h⁻¹ : G).1.map_rel_iff.mpr hu; rwa [autSubgroup_apply_eq_smul, hinvz] at this
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hku _ hadj', smul_inv_smul]
  exact ⟨h1 h.2.1 hk.1, h1 h.2.2 hk.2⟩

end LocalActionAndEdgeKernel

/-- `Prop`-packaged statement of Praeger's (1993) quasiprimitive $2$-arc-transitive O'Nan–Scott
classification theorem in universe `u`. -/
def PraegerQuasiprimitiveTwoArcStatement.{u} : Prop :=
  ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
    Γ.Connected → 3 ≤ Nat.card V → Γ.IsGroupSArcTransitive G 2 →
      MulAction.IsQuasiPreprimitive G V →
        ∃ t : QuasiprimitiveArcType, HasQuasiprimitiveArcType t G V

/-- Characterization of `SimpleGraph.PraegerQuasiprimitiveTwoArcStatement` as the four-type
quasiprimitive classification of finite connected $2$-arc-transitive graphs in universe `u`. -/
@[grind =]
lemma praegerQuasiprimitiveTwoArcStatement_iff.{u} :
    PraegerQuasiprimitiveTwoArcStatement.{u} ↔
      ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)),
        Γ.Connected → 3 ≤ Nat.card V → Γ.IsGroupSArcTransitive G 2 →
          MulAction.IsQuasiPreprimitive G V →
            ∃ t : QuasiprimitiveArcType, HasQuasiprimitiveArcType t G V := Iff.rfl

/-- `Prop`-packaged statement of the Thompson–Wielandt–Weiss (1979) edge-kernel theorem for finite
connected $(G, 2)$-arc-transitive graphs of valency $d \ge 3$ in universe `u`. -/
def WeissTwoArcEdgeKernelStatement.{u} : Prop :=
  ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) [Γ.LocallyFinite] (G : Subgroup (Γ ≃g Γ))
    (d : ℕ), 3 ≤ d → Γ.Connected → Γ.IsRegularOfDegree d → Γ.IsGroupSArcTransitive G 2 →
      ∀ (v w : V), Γ.Adj v w →
        ∃ p : ℕ, p.Prime ∧ IsPGroup p (edgePointwiseKernel Γ G v w)

/-- Characterization of `SimpleGraph.WeissTwoArcEdgeKernelStatement` as prime-powerity of the
edge pointwise kernel for finite connected $2$-arc-transitive graphs of valency $d \ge 3$. -/
@[grind =]
lemma weissTwoArcEdgeKernelStatement_iff.{u} :
    WeissTwoArcEdgeKernelStatement.{u} ↔
      ∀ (V : Type u) [Finite V] (Γ : SimpleGraph V) [Γ.LocallyFinite] (G : Subgroup (Γ ≃g Γ))
        (d : ℕ), 3 ≤ d → Γ.Connected → Γ.IsRegularOfDegree d → Γ.IsGroupSArcTransitive G 2 →
          ∀ (v w : V), Γ.Adj v w →
            ∃ p : ℕ, p.Prime ∧ IsPGroup p (edgePointwiseKernel Γ G v w) := Iff.rfl

end SimpleGraph
