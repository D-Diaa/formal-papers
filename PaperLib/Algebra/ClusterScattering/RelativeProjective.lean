module

public import PaperLib.Algebra.ClusterScattering.SpeciesProjective

/-!
# Relative Projective Representations in Subcategories $\mathcal{C}_Q$

This module constructs the relative projective representations `relProjRep hB₀ hacyc Q v`
(projective in the full subcategory $\mathcal{C}_Q$ of representations vanishing on
$Q \subseteq \mathrm{Fin}\, n$) for an acyclic $d$-skew-symmetrizable integer matrix $B_0$.

## Main declarations

- `TauCeti.SpeciesRep.projOfFinset`, `TauCeti.SpeciesRep.relProjTrace`,
  `TauCeti.SpeciesRep.relProjRep`, `TauCeti.SpeciesRep.relProjTrace_is_directSummand`,
  `TauCeti.SpeciesRep.relProjRep_vanish_on_Q`: finite direct sum $P_Q$, trace subrepresentation
  $\mathrm{trace}_{P_Q}(P_v) \in \mathrm{add}(P_Q)$, and relative projective quotient
  $\bar{P}_v = P_v / \mathrm{trace}_{P_Q}(P_v) \in \mathcal{C}_Q$.
- `TauCeti.SpeciesRep.homRelProjEquiv`, `TauCeti.SpeciesRep.ext1_relProjRep_subsingleton`:
  universal property $\mathrm{Hom}(\bar{P}_v, W) \simeq W_v$ and relative projectivity
  $\mathrm{Ext}^1(\bar{P}_v, W) = 0$ for all $W \in \mathcal{C}_Q$.
- `TauCeti.SpeciesRep.relProjTrace_sub_self_eq_bot`,
  `TauCeti.SpeciesRep.relProjRepSpaceSelfEquiv`, `TauCeti.SpeciesRep.finrank_end_relProjRep`,
  `TauCeti.SpeciesRep.isIndec_relProjRep`, `TauCeti.SpeciesRep.isIndec_projRep`,
  `TauCeti.SpeciesRep.relProjRep_pair_nonIso`: self-vertex identification, endomorphism dimension
  $(d_v)$, indecomposability of $\bar{P}_v$ and $P_v$, and pairwise non-isomorphism for distinct
  $u, v \notin Q$.
- `TauCeti.SpeciesRep.radRelProj`, `TauCeti.SpeciesRep.radRelProjQuotIsoSimple`,
  `TauCeti.SpeciesRep.radRelProj_is_directSummand_of_succ`,
  `TauCeti.SpeciesRep.hom_radRelProj_subsingleton`: relative radical $\mathrm{rad}(\bar{P}_v)$
  with $\bar{P}_v / \mathrm{rad}(\bar{P}_v) \cong S_v$, direct-summand decomposition over
  $\{\bar{P}_u \mid u \notin Q, (B_0)_{u, v} > 0\}$, and $\mathrm{Hom}$-vanishing criterion.
-/

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### Relative Projectives `relProjRep Q v` in the Subcategory $\mathcal{C}_Q$ -/

section RelativeProjectives

/-- Direct sum $P_Q = \bigoplus_{q \in Q} P_q$ of projectives on $Q \subseteq \mathrm{Fin}\, n$. -/
public abbrev projOfFinset (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) : SpeciesRep hB₀ :=
  piRep (fun q : Q ↦ projRep hB₀ hacyc q.1)

/-- Trace of $P_Q$ in $P_v$. -/
@[expose] public def relProjTrace (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (v : Fin n) : Subrep (projRep hB₀ hacyc v) :=
  Subrep.trace (projOfFinset hB₀ hacyc Q) (projRep hB₀ hacyc v)

/-- Relative projective $\bar{P}_v = P_v / \mathrm{trace}_{P_Q}(P_v)$ in $\mathcal{C}_Q$. -/
public abbrev relProjRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (v : Fin n) : SpeciesRep hB₀ :=
  (relProjTrace hB₀ hacyc Q v).quotRep

/-- Trace of $P_Q$ in $P_v$ is a direct summand of $P_Q^{\oplus m}$
(hence belongs to $\mathrm{add}(P_Q)$). -/
public theorem relProjTrace_is_directSummand (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (Q : Finset (Fin n)) (v : Fin n) :
    ∃ (m : ℕ) (K : SpeciesRep hB₀),
      Nonempty (RepIso (prodRep K (relProjTrace hB₀ hacyc Q v).toRep)
        (powRep (projOfFinset hB₀ hacyc Q) m)) := by
  let PQ := projOfFinset hB₀ hacyc Q
  let b := Module.finBasis (ZMod 2) (RepHom PQ (projRep hB₀ hacyc v))
  let m := Module.finrank (ZMod 2) (RepHom PQ (projRep hB₀ hacyc v))
  let φ : Fin m → RepHom PQ (relProjTrace hB₀ hacyc Q v).toRep := fun t ↦
    RepHom.mk' (fun i ↦
      { toFun := fun x ↦ ⟨(b t).apply i x, Submodule.mem_iSup_of_mem (b t) ⟨x, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
        map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x) })
      fun i j r y x ↦ Subtype.ext ((b t).comm i j r y x)
  let Φ : RepHom (powRep PQ m) (relProjTrace hB₀ hacyc Q v).toRep := piCoprod φ
  have hΦ_epi : Φ.IsEpi := by
    intro i ⟨w, hw⟩
    rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw with ⟨c, hc, rfl⟩
    have hterm : ∀ f : RepHom PQ (projRep hB₀ hacyc v),
        ∃ u : (powRep PQ m).space i, (Φ.apply i u).1 = c f := by
      intro f
      rcases hc f with ⟨x, hx⟩
      let u : (powRep PQ m).space i := fun t ↦ (b.repr f t) • x
      refine ⟨u, ?_⟩
      change ((piCoprod φ).apply i u).1 = c f
      rw [piCoprod_apply]
      have hval : ∀ (S : Finset (Fin m))
          (g : Fin m → (relProjTrace hB₀ hacyc Q v).toRep.space i),
          (∑ t ∈ S, g t).1 = ∑ t ∈ S, (g t).1 := by
        intro S g
        classical
        induction S using Finset.induction_on with
        | empty => rfl
        | insert t S ht ih =>
          rw [Finset.sum_insert ht, Finset.sum_insert ht]
          exact congr_arg ((g t).1 + ·) ih
      rw [hval]
      have hsum : ∑ t : Fin m, (b t).apply i ((b.repr f t) • x) = f.apply i x := by
        have hf : ∑ t : Fin m, (b.repr f t) • b t = f := b.sum_repr f
        have hfx := congr_arg (fun g : RepHom PQ (projRep hB₀ hacyc v) ↦ g.apply i x) hf
        rw [RepHom.apply_sum] at hfx
        refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hfx
        rw [← algebraMap_smul (VertexField d i), map_smul, algebraMap_smul]
        rfl
      exact hsum.trans hx
    choose u hu using hterm
    refine ⟨∑ f ∈ c.support, u f, Subtype.ext ?_⟩
    rw [map_sum]
    have hval : ∀ (S : Finset (RepHom PQ (projRep hB₀ hacyc v)))
        (g : RepHom PQ (projRep hB₀ hacyc v) → (relProjTrace hB₀ hacyc Q v).toRep.space i),
        (∑ f ∈ S, g f).1 = ∑ f ∈ S, (g f).1 := by
      intro S g
      classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert f S hf ih =>
        rw [Finset.sum_insert hf, Finset.sum_insert hf]
        exact congr_arg ((g f).1 + ·) ih
    rw [hval]
    change ∑ f ∈ c.support, (Φ.apply i (u f)).1 = ∑ f ∈ c.support, c f
    exact Finset.sum_congr rfl fun f _ ↦ hu f
  have hse : ShortExact (Subrep.ker Φ).incl Φ :=
    { mono := (Subrep.ker Φ).incl_isMono
      epi := hΦ_epi
      exact := fun i ↦ by
        change LinearMap.range (LinearMap.ker (Φ.apply i)).subtype = LinearMap.ker (Φ.apply i)
        exact Submodule.range_subtype _ }
  have hext : Subsingleton (RepExt1 (relProjTrace hB₀ hacyc Q v).toRep (Subrep.ker Φ).toRep) :=
    ShortExact.ext1_subsingleton_of_mono (relProjTrace hB₀ hacyc Q v).incl
      (relProjTrace hB₀ hacyc Q v).incl_isMono _ (ext1_projRep_subsingleton hB₀ hacyc v _)
  rcases hse.splits_right_iff_extClass_eq_zero.mpr (Subsingleton.elim _ _) with ⟨s, hs⟩
  exact ⟨m, (Subrep.ker Φ).toRep, ⟨hse.isoProdOfSplitsRight s hs⟩⟩

/-- Every relative projective `relProjRep Q v` vanishes at all vertices `q ∈ Q`. -/
public theorem relProjRep_vanish_on_Q (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (v : Fin n) {q : Fin n} (hq : q ∈ Q) :
    Subsingleton ((relProjRep hB₀ hacyc Q v).space q) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : (relProjRep hB₀ hacyc Q v).space q, z = 0 by rw [h0 x, h0 y]
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ w =>
    change (Submodule.Quotient.mk w :
      (projRep hB₀ hacyc v).space q ⧸ (relProjTrace hB₀ hacyc Q v).sub q) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let f : RepHom (projOfFinset hB₀ hacyc Q) (projRep hB₀ hacyc v) :=
      (projLift hB₀ hacyc q (projRep hB₀ hacyc v) w).comp
        (piProj (fun r : Q ↦ projRep hB₀ hacyc r.1) ⟨q, hq⟩)
    refine Submodule.mem_iSup_of_mem f
      ⟨(piIncl (fun r : Q ↦ projRep hB₀ hacyc r.1) ⟨q, hq⟩).apply q
        (projGen hB₀ hacyc q), ?_⟩
    have hpin : (piProj (fun r : Q ↦ projRep hB₀ hacyc r.1) ⟨q, hq⟩).apply q
        ((piIncl (fun r : Q ↦ projRep hB₀ hacyc r.1) ⟨q, hq⟩).apply q
          (projGen hB₀ hacyc q)) = projGen hB₀ hacyc q := by
      change Pi.single (M := fun r : Q ↦ (projRep hB₀ hacyc r.1).space q)
        ⟨q, hq⟩ (projGen hB₀ hacyc q) ⟨q, hq⟩ = projGen hB₀ hacyc q
      exact Pi.single_eq_same _ _
    change (projLift hB₀ hacyc q (projRep hB₀ hacyc v) w).apply q _ = w
    rw [hpin, projLift_apply_gen]

/-- Universal property of `relProjRep Q v` on $\mathcal{C}_Q$:
`Hom(relProjRep Q v, W) ≃ₗ[ZMod 2] W.space v` whenever $W_q = 0$ for all $q \in Q$. -/
@[expose] public def homRelProjEquiv (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (v : Fin n) (W : SpeciesRep hB₀)
    (hW : ∀ q ∈ Q, Subsingleton (W.space q)) :
    RepHom (relProjRep hB₀ hacyc Q v) W ≃ₗ[ZMod 2] W.space v := by
  let S := relProjTrace hB₀ hacyc Q v
  have hvan : ∀ (f : RepHom (projRep hB₀ hacyc v) W) (i : Fin n),
      S.sub i ≤ LinearMap.ker (f.apply i) := by
    intro f i w hw
    rw [LinearMap.mem_ker]
    rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw with ⟨c, hc, rfl⟩
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rcases hc g with ⟨x, hx⟩
    rw [← hx]
    have hfg0 : f.comp g = 0 := by
      have hsub : Subsingleton (RepHom (projOfFinset hB₀ hacyc Q) W) := by
        refine (homPiLeft (fun q : Q ↦ projRep hB₀ hacyc q.1)
          W).toEquiv.subsingleton_congr.mpr ?_
        exact @Pi.instSubsingleton _ _ (fun q ↦
          (homProjEquiv hB₀ hacyc q.1 W).toEquiv.subsingleton_congr.mpr (hW q.1 q.2))
      exact hsub.elim _ _
    exact congr_arg (fun φ : RepHom (projOfFinset hB₀ hacyc Q) W ↦ φ.apply i x) hfg0
  refine
    { toFun := fun ψ ↦ (homProjEquiv hB₀ hacyc v W) (ψ.comp S.quotMk)
      map_add' := fun ψ₁ ψ₂ ↦ by rw [RepHom.add_comp, map_add]
      map_smul' := fun c ψ ↦ by rw [RepHom.smul_comp, map_smul]; rfl
      invFun := fun w₀ ↦ S.liftQ (projLift hB₀ hacyc v W w₀) (hvan _)
      left_inv := fun ψ ↦ by
        ext i x
        induction x using Submodule.Quotient.induction_on with
        | _ u =>
          have hlift : projLift hB₀ hacyc v W
                ((homProjEquiv hB₀ hacyc v W) (ψ.comp S.quotMk)) =
              ψ.comp S.quotMk := (homProjEquiv hB₀ hacyc v W).symm_apply_apply _
          change (projLift hB₀ hacyc v W _).apply i u = ψ.apply i (S.quotMk.apply i u)
          rw [hlift]; rfl
      right_inv := fun w₀ ↦ by
        dsimp only
        rw [Subrep.liftQ_comp_quotMk]
        exact projLift_apply_gen hB₀ hacyc v W w₀ }

@[simp]
public theorem homRelProjEquiv_apply (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (v : Fin n) (W : SpeciesRep hB₀)
    (hW : ∀ q ∈ Q, Subsingleton (W.space q)) (ψ : RepHom (relProjRep hB₀ hacyc Q v) W) :
    homRelProjEquiv hB₀ hacyc Q v W hW ψ =
      homProjEquiv hB₀ hacyc v W (ψ.comp (relProjTrace hB₀ hacyc Q v).quotMk) := rfl

/-- Relative projectivity: $\mathrm{Ext}^1(\bar{P}_v, W) = 0$
for all $W \in \mathcal{C}_Q$. -/
public theorem ext1_relProjRep_subsingleton (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (Q : Finset (Fin n)) (v : Fin n) (W : SpeciesRep hB₀)
    (hW : ∀ q ∈ Q, Subsingleton (W.space q)) :
    Subsingleton (RepExt1 (relProjRep hB₀ hacyc Q v) W) := by
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  suffices h0 : ∀ η : RepExt1 (relProjRep hB₀ hacyc Q v) W, η = 0 by
    rw [h0 η₁, h0 η₂]
  intro η
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change RepExt1.mk ξ = 0
    rw [← ShortExact.extClass_extRep ξ, ← ShortExact.splits_right_iff_extClass_eq_zero]
    have hEQ : ∀ q ∈ Q, Subsingleton ((extRep ξ).space q) := fun q hq ↦ by
      have h1 := hW q hq
      have h2 := relProjRep_vanish_on_Q hB₀ hacyc Q v hq
      exact ⟨fun a b ↦ Prod.ext (h1.elim a.1 b.1) (h2.elim a.2 b.2)⟩
    let g := (relProjTrace hB₀ hacyc Q v).quotMk.apply v (projGen hB₀ hacyc v)
    let s : RepHom (relProjRep hB₀ hacyc Q v) (extRep ξ) :=
      (homRelProjEquiv hB₀ hacyc Q v (extRep ξ) hEQ).symm (0, g)
    refine ⟨s, ?_⟩
    apply (homRelProjEquiv hB₀ hacyc Q v (relProjRep hB₀ hacyc Q v)
      (fun q hq ↦ relProjRep_vanish_on_Q hB₀ hacyc Q v hq)).injective
    have hs := (homRelProjEquiv hB₀ hacyc Q v (extRep ξ) hEQ).apply_symm_apply (0, g)
    change (extRepSnd ξ).apply v (s.apply v g) = g
    have hs' : s.apply v g = (0, g) := hs
    rw [hs']; rfl

/-- For `v ∉ Q`, the trace of `P_Q` in `P_v` vanishes at vertex `v`. -/
public theorem relProjTrace_sub_self_eq_bot (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (Q : Finset (Fin n)) {v : Fin n} (hv : v ∉ Q) :
    (relProjTrace hB₀ hacyc Q v).sub v = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw with ⟨c, hc, rfl⟩
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rcases hc g with ⟨x, hx⟩
  rw [← hx]
  have hg0 : g.apply v x = 0 := by
    have hsum : g = ∑ q : Q, (g.comp (piIncl (fun r : Q ↦ projRep hB₀ hacyc r.1) q)).comp
        (piProj (fun r : Q ↦ projRep hB₀ hacyc r.1) q) := by
      calc
        g = g.comp (RepHom.id (projOfFinset hB₀ hacyc Q)) := (RepHom.comp_id g).symm
        _ = g.comp (∑ q : Q, (piIncl _ q).comp (piProj _ q)) := by rw [sum_piIncl_comp_piProj]
        _ = _ := by
          rw [RepHom.comp_sum]
          refine Finset.sum_congr rfl fun q _ ↦ (RepHom.comp_assoc _ _ _).symm
    conv_lhs => rw [hsum]
    rw [RepHom.apply_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hqv : q.1 ≠ v := fun heq ↦ hv (heq ▸ q.2)
    by_cases htr : Relation.TransGen (HasDiagramArrow B₀) q.1 v
    · have hno : ¬ Relation.TransGen (HasDiagramArrow B₀) v q.1 :=
        fun htr' ↦ hacyc v (Relation.TransGen.trans htr' htr)
      have hsub := projRep_space_subsingleton_of_not_transGen hB₀ hacyc hqv.symm hno
      have h0 : x q = 0 := hsub.elim _ _
      change (g.comp (piIncl _ q)).apply v (x q) = 0
      rw [h0, map_zero]
    · have hsub := projRep_space_subsingleton_of_not_transGen hB₀ hacyc hqv htr
      have hHom0 : Subsingleton (RepHom (projRep hB₀ hacyc q.1) (projRep hB₀ hacyc v)) :=
        (homProjEquiv hB₀ hacyc q.1 (projRep hB₀ hacyc v)).toEquiv.subsingleton_congr.mpr hsub
      have hcomp0 : g.comp (piIncl (fun r : Q ↦ projRep hB₀ hacyc r.1) q) = 0 := hHom0.elim _ _
      change (g.comp (piIncl _ q)).apply v (x q) = 0
      rw [hcomp0]; rfl
  exact hg0

/-- For $v \notin Q$, $(\bar{P}_v)_v \simeq \mathrm{VertexField}\, d\, v$. -/
@[expose]
public def relProjRepSpaceSelfEquiv (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) {v : Fin n} (hv : v ∉ Q) :
    (relProjRep hB₀ hacyc Q v).space v ≃ₗ[VertexField d v] VertexField d v := by
  have hbot : (relProjTrace hB₀ hacyc Q v).sub v = ⊥ :=
    relProjTrace_sub_self_eq_bot hB₀ hacyc Q hv
  let e1 : (relProjRep hB₀ hacyc Q v).space v ≃ₗ[VertexField d v]
      (projRep hB₀ hacyc v).space v :=
    (Submodule.quotEquivOfEq _ ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
  exact e1.trans (projRepSpaceSelfEquiv hB₀ hacyc v)

/-- Endomorphism $\mathbb{F}_2$-dimension of `relProjRep Q v` for `v ∉ Q`:
$\dim_{\mathbb{F}_2} \mathrm{End}(\bar{P}_v) = (d_v)$. -/
public theorem finrank_end_relProjRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) {v : Fin n} (hv : v ∉ Q) :
    Module.finrank (ZMod 2)
      (RepHom (relProjRep hB₀ hacyc Q v) (relProjRep hB₀ hacyc Q v)) = (d v).toNat := by
  have hQ : ∀ q ∈ Q, Subsingleton ((relProjRep hB₀ hacyc Q v).space q) :=
    fun q hq ↦ relProjRep_vanish_on_Q hB₀ hacyc Q v hq
  rw [(homRelProjEquiv hB₀ hacyc Q v _ hQ).finrank_eq,
    finrank_zmod_space, (relProjRepSpaceSelfEquiv hB₀ hacyc Q hv).finrank_eq,
    Module.finrank_self, mul_one]

/-- Every relative projective $\bar{P}_v$ ($v \notin Q$) is indecomposable. -/
public theorem isIndec_relProjRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) {v : Fin n} (hv : v ∉ Q) :
    IsIndec (relProjRep hB₀ hacyc Q v) := by
  have hdim1 : Module.finrank (VertexField d v) ((relProjRep hB₀ hacyc Q v).space v) = 1 := by
    rw [(relProjRepSpaceSelfEquiv hB₀ hacyc Q hv).finrank_eq, Module.finrank_self]
  refine ⟨?_, ?_⟩
  · intro h0
    have hsub := (totalDim_eq_zero_iff _).mp h0 v
    rw [Module.finrank_zero_of_subsingleton] at hdim1
    omega
  · intro A B ⟨e⟩
    have hAQ : ∀ q ∈ Q, Subsingleton (A.space q) := fun q hq ↦ by
      have hPQ := relProjRep_vanish_on_Q hB₀ hacyc Q v hq
      have hProd : Subsingleton (A.space q × B.space q) :=
        (e.toLinearEquiv q).toEquiv.subsingleton_congr.mp hPQ
      exact ⟨fun a₁ a₂ ↦ (Prod.mk.inj (hProd.elim (a₁, 0) (a₂, 0))).1⟩
    have hBQ : ∀ q ∈ Q, Subsingleton (B.space q) := fun q hq ↦ by
      have hPQ := relProjRep_vanish_on_Q hB₀ hacyc Q v hq
      have hProd : Subsingleton (A.space q × B.space q) :=
        (e.toLinearEquiv q).toEquiv.subsingleton_congr.mp hPQ
      exact ⟨fun b₁ b₂ ↦ (Prod.mk.inj (hProd.elim (0, b₁) (0, b₂))).2⟩
    have hsum : Module.finrank (VertexField d v) (A.space v) +
        Module.finrank (VertexField d v) (B.space v) = 1 := by
      have he := (e.toLinearEquiv v).finrank_eq
      change _ = Module.finrank (VertexField d v) (A.space v × B.space v) at he
      rw [Module.finrank_prod] at he
      omega
    by_cases hA : Module.finrank (VertexField d v) (A.space v) = 0
    · left
      have hAsub : Subsingleton (A.space v) := Module.finrank_zero_iff.mp hA
      have hHom0 : Subsingleton (RepHom (relProjRep hB₀ hacyc Q v) A) :=
        (homRelProjEquiv hB₀ hacyc Q v A hAQ).toEquiv.subsingleton_congr.mpr hAsub
      have hp0 : (prodFst A B).comp e.toHom = 0 := hHom0.elim _ _
      rw [totalDim_eq_zero_iff]
      intro i
      refine ⟨fun a₁ a₂ ↦ ?_⟩
      have h1 : ((prodFst A B).comp e.toHom).apply i (e.invHom.apply i (a₁, 0)) = 0 := by
        rw [hp0]; rfl
      have h2 : ((prodFst A B).comp e.toHom).apply i (e.invHom.apply i (a₂, 0)) = 0 := by
        rw [hp0]; rfl
      have hc1 : e.toHom.apply i (e.invHom.apply i (a₁, 0)) = (a₁, 0) :=
        congr_arg (fun φ : RepHom (prodRep A B) (prodRep A B) ↦ φ.apply i (a₁, 0)) e.comp_inv
      have hc2 : e.toHom.apply i (e.invHom.apply i (a₂, 0)) = (a₂, 0) :=
        congr_arg (fun φ : RepHom (prodRep A B) (prodRep A B) ↦ φ.apply i (a₂, 0)) e.comp_inv
      simp only [RepHom.comp_apply, hc1, hc2, prodFst_apply] at h1 h2
      exact h1.trans h2.symm
    · right
      have hB : Module.finrank (VertexField d v) (B.space v) = 0 := by omega
      have hBsub : Subsingleton (B.space v) := Module.finrank_zero_iff.mp hB
      have hHom0 : Subsingleton (RepHom (relProjRep hB₀ hacyc Q v) B) :=
        (homRelProjEquiv hB₀ hacyc Q v B hBQ).toEquiv.subsingleton_congr.mpr hBsub
      have hp0 : (prodSnd A B).comp e.toHom = 0 := hHom0.elim _ _
      rw [totalDim_eq_zero_iff]
      intro i
      refine ⟨fun b₁ b₂ ↦ ?_⟩
      have h1 : ((prodSnd A B).comp e.toHom).apply i (e.invHom.apply i (0, b₁)) = 0 := by
        rw [hp0]; rfl
      have h2 : ((prodSnd A B).comp e.toHom).apply i (e.invHom.apply i (0, b₂)) = 0 := by
        rw [hp0]; rfl
      have hc1 : e.toHom.apply i (e.invHom.apply i (0, b₁)) = (0, b₁) :=
        congr_arg (fun φ : RepHom (prodRep A B) (prodRep A B) ↦ φ.apply i (0, b₁)) e.comp_inv
      have hc2 : e.toHom.apply i (e.invHom.apply i (0, b₂)) = (0, b₂) :=
        congr_arg (fun φ : RepHom (prodRep A B) (prodRep A B) ↦ φ.apply i (0, b₂)) e.comp_inv
      simp only [RepHom.comp_apply, hc1, hc2, prodSnd_apply] at h1 h2
      exact h1.trans h2.symm

/-- Every projective $P_v$ is indecomposable. -/
public theorem isIndec_projRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) : IsIndec (projRep hB₀ hacyc v) := by
  have hbot : ∀ i, (relProjTrace hB₀ hacyc ∅ v).sub i = ⊥ := by
    intro i
    rw [eq_bot_iff]
    intro w hw
    rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw with ⟨c, hc, rfl⟩
    rw [Finsupp.sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rcases hc g with ⟨x, hx⟩
    have hx0 : x = 0 := by funext q; exact Finset.notMem_empty q.1 q.2 |>.elim
    rw [← hx, hx0, map_zero]
    exact Submodule.zero_mem _
  have e : RepIso (relProjRep hB₀ hacyc ∅ v) (projRep hB₀ hacyc v) := by
    refine RepIso.ofBijective ((relProjTrace hB₀ hacyc ∅ v).liftQ (RepHom.id _)
      (fun i ↦ by rw [hbot i]; exact bot_le)) ?_ ?_
    · intro i x₁ x₂ h
      induction x₁ using Submodule.Quotient.induction_on with
      | _ u₁ =>
        induction x₂ using Submodule.Quotient.induction_on with
        | _ u₂ =>
          have hu : u₁ = u₂ := h
          subst hu; rfl
    · intro i u
      exact ⟨Submodule.Quotient.mk u, rfl⟩
  exact (isIndec_relProjRep hB₀ hacyc ∅ (Finset.notMem_empty v)).of_iso e

/-- Distinct relative projectives $\bar{P}_u, \bar{P}_v$ ($u, v \notin Q$, $u \neq v$) are
non-isomorphic. -/
public theorem relProjRep_pair_nonIso (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) {u v : Fin n} (hu : u ∉ Q) (hv : v ∉ Q) (hne : u ≠ v) :
    IsEmpty (RepIso (relProjRep hB₀ hacyc Q u) (relProjRep hB₀ hacyc Q v)) := by
  refine ⟨fun e ↦ ?_⟩
  have hnu : Nontrivial ((relProjRep hB₀ hacyc Q u).space u) :=
    (relProjRepSpaceSelfEquiv hB₀ hacyc Q hu).toEquiv.nontrivial_congr.mpr inferInstance
  have hnv : Nontrivial ((relProjRep hB₀ hacyc Q v).space v) :=
    (relProjRepSpaceSelfEquiv hB₀ hacyc Q hv).toEquiv.nontrivial_congr.mpr inferInstance
  have h1 : Nontrivial ((relProjRep hB₀ hacyc Q u).space v) :=
    (e.toLinearEquiv v).toEquiv.nontrivial_congr.mpr hnv
  have h2 : Nontrivial ((relProjRep hB₀ hacyc Q v).space u) :=
    (e.toLinearEquiv u).toEquiv.nontrivial_congr.mp hnu
  have hp1 : ¬ Subsingleton ((projRep hB₀ hacyc u).space v) := by
    intro hsub
    have hqsub : Subsingleton ((relProjRep hB₀ hacyc Q u).space v) :=
      ⟨fun x y ↦ by
        induction x using Submodule.Quotient.induction_on with
        | _ a =>
          induction y using Submodule.Quotient.induction_on with
          | _ b => rw [hsub.elim a b]⟩
    exact not_subsingleton_iff_nontrivial.mpr h1 hqsub
  have hp2 : ¬ Subsingleton ((projRep hB₀ hacyc v).space u) := by
    intro hsub
    have hqsub : Subsingleton ((relProjRep hB₀ hacyc Q v).space u) :=
      ⟨fun x y ↦ by
        induction x using Submodule.Quotient.induction_on with
        | _ a =>
          induction y using Submodule.Quotient.induction_on with
          | _ b => rw [hsub.elim a b]⟩
    exact not_subsingleton_iff_nontrivial.mpr h2 hqsub
  have htr1 : Relation.TransGen (HasDiagramArrow B₀) v u := by
    by_contra hno
    exact hp1 (projRep_space_subsingleton_of_not_transGen hB₀ hacyc hne.symm hno)
  have htr2 : Relation.TransGen (HasDiagramArrow B₀) u v := by
    by_contra hno
    exact hp2 (projRep_space_subsingleton_of_not_transGen hB₀ hacyc hne hno)
  exact hacyc u (Relation.TransGen.trans htr2 htr1)

/-- Radical subrepresentation $\mathrm{rad}(\bar{P}_v)$ as the image of
$\mathrm{rad}(P_v)$ in $\bar{P}_v$. -/
@[expose] public def radRelProj (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (v : Fin n) : Subrep (relProjRep hB₀ hacyc Q v) :=
  Subrep.im ((relProjTrace hB₀ hacyc Q v).quotMk.comp (radProj hB₀ hacyc v).incl)

/-- For $v \notin Q$, $\bar{P}_v / \mathrm{rad}(\bar{P}_v) \cong S_v$. -/
@[expose]
public def radRelProjQuotIsoSimple (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) {v : Fin n} (hv : v ∉ Q) :
    RepIso (radRelProj hB₀ hacyc Q v).quotRep (simpleRep hB₀ v) := by
  have hbot : (relProjTrace hB₀ hacyc Q v).sub v = ⊥ :=
    relProjTrace_sub_self_eq_bot hB₀ hacyc Q hv
  let π : RepHom (projRep hB₀ hacyc v) (simpleRep hB₀ v) :=
    (radProjQuotIsoSimple hB₀ hacyc v).toHom.comp (radProj hB₀ hacyc v).quotMk
  have hkerTrace : ∀ i, (relProjTrace hB₀ hacyc Q v).sub i ≤ LinearMap.ker (π.apply i) := by
    intro i w hw
    rw [LinearMap.mem_ker]
    by_cases hi : i = v
    · subst hi
      rw [hbot, Submodule.mem_bot] at hw
      rw [hw, map_zero]
    · funext p; exact absurd p.down hi
  let πbar : RepHom (relProjRep hB₀ hacyc Q v) (simpleRep hB₀ v) :=
    (relProjTrace hB₀ hacyc Q v).liftQ π hkerTrace
  have hkerRad : ∀ i, (radRelProj hB₀ hacyc Q v).sub i ≤ LinearMap.ker (πbar.apply i) := by
    rintro i _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change π.apply i x.1 = 0
    have hq0 : (radProj hB₀ hacyc v).quotMk.apply i x.1 = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr x.2
    simp [π, hq0]
  let g : RepHom (radRelProj hB₀ hacyc Q v).quotRep (simpleRep hB₀ v) :=
    (radRelProj hB₀ hacyc Q v).liftQ πbar hkerRad
  refine RepIso.ofBijective g ?_ ?_
  · intro i z₁ z₂ hz
    induction z₁ using Submodule.Quotient.induction_on with
    | _ q₁ =>
      induction z₂ using Submodule.Quotient.induction_on with
      | _ q₂ =>
        induction q₁ using Submodule.Quotient.induction_on with
        | _ f₁ =>
          induction q₂ using Submodule.Quotient.induction_on with
          | _ f₂ =>
            let q₁' : (relProjRep hB₀ hacyc Q v).space i := Submodule.Quotient.mk f₁
            let q₂' : (relProjRep hB₀ hacyc Q v).space i := Submodule.Quotient.mk f₂
            change (Submodule.Quotient.mk q₁' :
              (relProjRep hB₀ hacyc Q v).space i ⧸ (radRelProj hB₀ hacyc Q v).sub i) =
              Submodule.Quotient.mk q₂'
            rw [Submodule.Quotient.eq]
            have hdiff : π.apply i (f₁ - f₂) = 0 := by
              rw [map_sub]; exact sub_eq_zero.mpr hz
            have hq0 : (radProj hB₀ hacyc v).quotMk.apply i (f₁ - f₂) = 0 :=
              ((radProjQuotIsoSimple hB₀ hacyc v).toLinearEquiv i).injective
                (hdiff.trans (map_zero _).symm)
            have hmem : f₁ - f₂ ∈ (radProj hB₀ hacyc v).sub i :=
              (Submodule.Quotient.mk_eq_zero _).mp hq0
            exact ⟨⟨f₁ - f₂, hmem⟩, rfl⟩
  · intro i y
    rcases ((radProjQuotIsoSimple hB₀ hacyc v).toLinearEquiv i).surjective y with ⟨q, hq⟩
    induction q using Submodule.Quotient.induction_on with
    | _ f =>
      exact ⟨Submodule.Quotient.mk (Submodule.Quotient.mk f), hq⟩

/-- For $v \notin Q$, $\mathrm{rad}(\bar{P}_v)$ is a direct summand of a finite direct sum
of relative projectives $\bar{P}_u$ with $u \notin Q$ and $(B_0)_{u,v} > 0$. -/
public theorem radRelProj_is_directSummand_of_succ (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (Q : Finset (Fin n)) {v : Fin n} (_hv : v ∉ Q) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Fin n) (K : SpeciesRep hB₀),
      (∀ t : ι, u t ∉ Q ∧ 0 < B₀ (u t) v) ∧
      Nonempty (RepIso (prodRep K (radRelProj hB₀ hacyc Q v).toRep)
        (piRep (fun t : ι ↦ relProjRep hB₀ hacyc Q (u t)))) := by
  classical
  rcases radProj_is_directSummand_of_succ hB₀ hacyc v
    with ⟨ι₀, ftι₀, u₀, K₀, hu₀, ⟨e₀⟩⟩
  let P₀ : ι₀ → SpeciesRep hB₀ := fun t ↦ projRep hB₀ hacyc (u₀ t)
  let qRad : RepHom (radProj hB₀ hacyc v).toRep (radRelProj hB₀ hacyc Q v).toRep :=
    Subrep.toIm ((relProjTrace hB₀ hacyc Q v).quotMk.comp (radProj hB₀ hacyc v).incl)
  have hqRad_epi : qRad.IsEpi := Subrep.toIm_isEpi _
  let ψ₀ : RepHom (piRep P₀) (radRelProj hB₀ hacyc Q v).toRep :=
    qRad.comp ((prodSnd K₀ (radProj hB₀ hacyc v).toRep).comp e₀.invHom)
  have hψ₀_epi : ψ₀.IsEpi :=
    RepHom.isEpi_comp hqRad_epi (RepHom.isEpi_comp (fun _ y ↦ ⟨(0, y), rfl⟩)
      (fun i ↦ (e₀.symm.toLinearEquiv i).surjective))
  have hRadQ : ∀ q ∈ Q, Subsingleton ((radRelProj hB₀ hacyc Q v).toRep.space q) :=
    fun q hq ↦ by
      have hP := relProjRep_vanish_on_Q hB₀ hacyc Q v hq
      exact ⟨fun a b ↦ Subtype.ext (hP.elim a.1 b.1)⟩
  let ι := {t : ι₀ // u₀ t ∉ Q}
  let ftι : Fintype ι := Subtype.fintype _
  let u : ι → Fin n := fun t ↦ u₀ t.1
  let F : ι → SpeciesRep hB₀ := fun t ↦ relProjRep hB₀ hacyc Q (u t)
  let ψbar : ∀ t : ι, RepHom (F t) (radRelProj hB₀ hacyc Q v).toRep := fun t ↦
    let f_t : RepHom (projRep hB₀ hacyc (u t)) (radRelProj hB₀ hacyc Q v).toRep :=
      ψ₀.comp (piIncl P₀ t.1)
    (homRelProjEquiv hB₀ hacyc Q (u t) _ hRadQ).symm
      ((homProjEquiv hB₀ hacyc (u t) _) f_t)
  have hψbar_comp : ∀ t : ι,
      (ψbar t).comp (relProjTrace hB₀ hacyc Q (u t)).quotMk =
        ψ₀.comp (piIncl P₀ t.1) := fun t ↦ by
    apply (homProjEquiv hB₀ hacyc (u t) _).injective
    exact (homRelProjEquiv hB₀ hacyc Q (u t) _ hRadQ).apply_symm_apply _
  let Φ : RepHom (piRep F) (radRelProj hB₀ hacyc Q v).toRep := piCoprod ψbar
  have hΦ_epi : Φ.IsEpi := by
    intro i y
    rcases hψ₀_epi i y with ⟨x, hx⟩
    let x' : (piRep F).space i :=
      fun t ↦ (relProjTrace hB₀ hacyc Q (u t)).quotMk.apply i (x t.1)
    refine ⟨x', ?_⟩
    rw [piCoprod_apply, ← hx]
    have hx_decomp : ψ₀.apply i x =
        ∑ s : ι₀, (ψ₀.comp (piIncl P₀ s)).apply i (x s) := by
      have hsum : ψ₀ = ∑ s : ι₀, (ψ₀.comp (piIncl P₀ s)).comp (piProj P₀ s) := by
        calc
          ψ₀ = ψ₀.comp (RepHom.id _) := (RepHom.comp_id ψ₀).symm
          _ = ψ₀.comp (∑ s : ι₀, (piIncl P₀ s).comp (piProj P₀ s)) := by
            rw [sum_piIncl_comp_piProj]
          _ = _ := by
            rw [RepHom.comp_sum]
            refine Finset.sum_congr rfl fun s _ ↦ (RepHom.comp_assoc _ _ _).symm
      conv_lhs => rw [hsum]
      rw [RepHom.apply_sum]
      rfl
    rw [hx_decomp]
    have hzero_Q : ∀ s : ι₀, u₀ s ∈ Q →
        (ψ₀.comp (piIncl P₀ s)).apply i (x s) = 0 := by
      intro s hs
      have hsub : Subsingleton (RepHom (P₀ s) (radRelProj hB₀ hacyc Q v).toRep) :=
        (homProjEquiv hB₀ hacyc (u₀ s) _).toEquiv.subsingleton_congr.mpr (hRadQ (u₀ s) hs)
      have h0 : ψ₀.comp (piIncl P₀ s) = 0 := hsub.elim _ _
      rw [h0]; rfl
    have hfilt := Finset.sum_subtype (F := ftι)
      (Finset.univ.filter (fun s : ι₀ ↦ u₀ s ∉ Q))
      (p := fun s : ι₀ ↦ u₀ s ∉ Q) (fun s ↦ by simp)
      (fun s ↦ (ψ₀.comp (piIncl P₀ s)).apply i (x s))
    have hsubsum : ∑ s : ι₀, (ψ₀.comp (piIncl P₀ s)).apply i (x s) =
        ∑ s ∈ Finset.univ.filter (fun s : ι₀ ↦ u₀ s ∉ Q),
          (ψ₀.comp (piIncl P₀ s)).apply i (x s) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      rw [Finset.mem_filter] at hs
      push Not at hs
      exact hzero_Q s (hs (Finset.mem_univ s))
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans (hsubsum.trans hfilt).symm
    change ((ψbar t).comp (relProjTrace hB₀ hacyc Q (u t)).quotMk).apply i (x t.1) = _
    rw [hψbar_comp t]
  have hse : ShortExact (Subrep.ker Φ).incl Φ :=
    { mono := (Subrep.ker Φ).incl_isMono
      epi := hΦ_epi
      exact := fun i ↦ by
        change LinearMap.range (LinearMap.ker (Φ.apply i)).subtype = LinearMap.ker (Φ.apply i)
        exact Submodule.range_subtype _ }
  have hKerQ : ∀ q ∈ Q, Subsingleton ((Subrep.ker Φ).toRep.space q) := fun q hq ↦ by
    have hPiQ : Subsingleton ((piRep F).space q) :=
      @Pi.instSubsingleton _ _ (fun t ↦ relProjRep_vanish_on_Q hB₀ hacyc Q (u t) hq)
    exact ⟨fun a b ↦ Subtype.ext (hPiQ.elim a.1 b.1)⟩
  have hext : Subsingleton (RepExt1 (radRelProj hB₀ hacyc Q v).toRep (Subrep.ker Φ).toRep) :=
    ShortExact.ext1_subsingleton_of_mono (radRelProj hB₀ hacyc Q v).incl
      (radRelProj hB₀ hacyc Q v).incl_isMono _
      (ext1_relProjRep_subsingleton hB₀ hacyc Q v _ hKerQ)
  rcases hse.splits_right_iff_extClass_eq_zero.mpr (Subsingleton.elim _ _) with ⟨s, hs⟩
  exact ⟨ι, ftι, u, (Subrep.ker Φ).toRep, fun t ↦ ⟨t.2, hu₀ t.1⟩,
    ⟨hse.isoProdOfSplitsRight s hs⟩⟩

/-- If `Hom(X, relProjRep Q u) = 0` for all successors `u ∉ Q` with `B₀ u v > 0`, then
`Hom(X, radRelProj Q v) = 0`. -/
public theorem hom_radRelProj_subsingleton (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (Q : Finset (Fin n)) {v : Fin n} (hv : v ∉ Q)
    (X : SpeciesRep hB₀)
    (hX : ∀ u : Fin n, u ∉ Q → 0 < B₀ u v →
      Subsingleton (RepHom X (relProjRep hB₀ hacyc Q u))) :
    Subsingleton (RepHom X (radRelProj hB₀ hacyc Q v).toRep) := by
  rcases radRelProj_is_directSummand_of_succ hB₀ hacyc Q hv with ⟨ι, _, u, K, hu, ⟨e⟩⟩
  have hPi : Subsingleton (RepHom X (piRep (fun t : ι ↦ relProjRep hB₀ hacyc Q (u t)))) :=
    (homPiRight X (fun t : ι ↦ relProjRep hB₀ hacyc Q (u t))).toEquiv.subsingleton_congr.mpr
      (@Pi.instSubsingleton _ _ (fun t ↦ hX (u t) (hu t).1 (hu t).2))
  have hProd : Subsingleton (RepHom X (prodRep K (radRelProj hB₀ hacyc Q v).toRep)) :=
    (e.homEquivRight X).toEquiv.subsingleton_congr.mpr hPi
  have hPair : Subsingleton (RepHom X K × RepHom X (radRelProj hB₀ hacyc Q v).toRep) :=
    (homProdRight X K (radRelProj hB₀ hacyc Q v).toRep).toEquiv.subsingleton_congr.mp hProd
  exact ⟨fun f g ↦ (Prod.mk.inj (hPair.elim (0, f) (0, g))).2⟩

end RelativeProjectives

end SpeciesRep

end TauCeti
