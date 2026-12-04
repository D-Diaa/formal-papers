module

public import PaperLib.GroupTheory.Semigroup.MaximalSubgroupPresentation

/-!
# Singular-Square Presentations of Maximal Subgroups of $\mathrm{PG}(P(S))$

Spanning-tree singular-square group presentations for maximal subgroups of the free projection-
generated regular $*$-semigroup $\mathrm{PG}(P(S))$, realizing `thm:pgmaxq`:

1. **General spanning-tree presentation (`thm:pgmaxq`, part 1)**:
   `Semigroup.pgMaximalSubgroupMulEquivSingularSquareConj` shows that for any regular
   $*$-semigroup $S$, projection $p_0 \in P(S)$, and spanning tree $T$ of $\mathrm{GH}(D_{p_0})$,
   $H_{x_{p_0}} \le \mathrm{PG}(P(S))$ is isomorphic to
   `PresentedGroup (oneRels (treeEdges T) ∪ pgConjRels e₀ ∪ sqRels e₀)`.
2. **Specialization when $P_D \subseteq T$ (`thm:pgmaxq`, part 2)**:
   `Semigroup.pgConjEquivInv`, `Semigroup.pgMaximalSubgroupMulEquivSingularSquareInv`, and
   `Semigroup.exists_spanningTree_pgMaximalSubgroupMulEquivSingularSquareInv` simplify `pgConjRels`
   to `invRels e₀` ($a_e a_{e^*} = 1$) whenever `DProj e₀ ⊆ treeEdges T` (which always exists when
   $S$ is projection-generated).
3. **`[Nontrivial]` witnesses**: on `RectangularStarBand (Fin 2)` the maximal subgroup of
   $\mathrm{PG}(P)$ collapses to `Subsingleton` (contrasting with `FreeGroup Unit` in
   $\mathrm{IG}(E)$), whereas on `RectangularStarBand (Fin 3)` the maximal subgroup of
   $\mathrm{PG}(P)$ is `Nontrivial`.

## Main declarations

- `Semigroup.pgMaximalSubgroupMulEquivSingularSquareConj`
- `Semigroup.pgConjEquivInv`
- `Semigroup.pgMaximalSubgroupMulEquivSingularSquareInv`
- `Semigroup.exists_spanningTree_pgMaximalSubgroupMulEquivSingularSquareInv`
- `Semigroup.exists_nontrivial_pg_collapse_and_nontrivial_subgroup`
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Singular-Square Presentation for Maximal Subgroups of $\mathrm{PG}(P(S))$ -/

section PGPresentation

open PresentedSemigroup

private lemma greenR_mul_right_of_greenL {S : Type*} [Semigroup S] {a b e : S}
    (hL : GreenL a b) (hR : GreenR (a * e) a) : GreenR (b * e) b := by
  refine ⟨greenRLE_mul_right b e, ?_⟩
  obtain ⟨p, hp⟩ := hL.2; obtain ⟨q, hq⟩ := hR.2; refine ⟨q, ?_⟩
  cases p with
  | one =>
    rw [show a = b from WithOne.coe_inj.mp (by simpa only [one_mul] using hp)] at hq; exact hq
  | coe s =>
    have hba : s * a = b := WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hp)
    calc (↑(b * e) : WithOne S) * q = ↑s * (↑(a * e) * q) := by
          rw [← hba]; simp only [WithOne.coe_mul, mul_assoc]
      _ = ↑b := by rw [hq, ← WithOne.coe_mul, hba]

private lemma greenR_mul_right_of_proj_greenR {S : Type*} [RegularStarSemigroup S] {t x : S}
    (ht : t ∈ RegularStarSemigroup.projections S) (hR : GreenR (t * x) t) :
    t * x * star x * t = t := by
  have h1 := RegularStarSemigroup.eq_mul_star_of_mem_projections_of_greenR ht hR.symm
  rw [star_mul, ht.2, ← mul_assoc] at h1; exact h1.symm

private lemma pg_extra_rel_eq {S : Type*} [RegularStarSemigroup S] {e₀ : IdempotentPoset S}
    {T : SimpleGraph (GHVertex e₀)} (ctx : IdempotentElimEnv e₀ T (pgFromIGRels S))
    {j j₁ l : Quotient (greenLDSetoid e₀.val)} {p q : RegularStarSemigroup.projections S}
    {hp_ne : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj j
        ↑(of (pgFromIGRels S) ⟨p.1, p.2.1⟩) ≠ none}
    {hq_ne : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj j₁
        ↑(of (pgFromIGRels S) ⟨q.1, q.2.1⟩) ≠ none}
    {hpq_ne : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj j
        ↑(of (pgFromIGRels S) ⟨p.1 * q.1,
          RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩) ≠ none}
    (hj₁ : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj j
        ↑(of (pgFromIGRels S) ⟨p.1, p.2.1⟩) = some j₁)
    (hl : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj j₁
        ↑(of (pgFromIGRels S) ⟨q.1, q.2.1⟩) = some l)
    (hact_pq : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj j
        ↑(of (pgFromIGRels S) ⟨p.1 * q.1,
          RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩) = some l) :
    (ctx.elimGen ⟨(j, ⟨p.1, p.2.1⟩), hp_ne⟩ :
        PresentedGroup (oneRels (treeEdges T) ∪ pgConjRels e₀ ∪ sqRels e₀)) *
      ctx.elimGen ⟨(j₁, ⟨q.1, q.2.1⟩), hq_ne⟩ =
      ctx.elimGen
        ⟨(j, ⟨p.1 * q.1, RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩),
          hpq_ne⟩ := by
  let relsG := oneRels (treeEdges T) ∪ pgConjRels e₀ ∪ sqRels e₀
  let p' : IdempotentPoset S := ⟨p.1, p.2.1⟩
  let q' : IdempotentPoset S := ⟨q.1, q.2.1⟩
  let pq' : IdempotentPoset S :=
    ⟨p.1 * q.1, RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections p.2 q.2⟩
  have hsq_sub : sqRels e₀ ⊆ relsG := Set.subset_union_right
  have hconj_sub : pgConjRels e₀ ⊆ relsG := Set.subset_union_right.trans Set.subset_union_left
  obtain ⟨t₀, ht₀⟩ := DIdempotent.lVertex_surjective (e₀ := e₀) j
  let t : DIdempotent e₀ := t₀.starMul
  have htL : t.lVertex = j := (DIdempotent.lVertex_starMul t₀).trans ht₀
  have ht_proj : t.val.val ∈ RegularStarSemigroup.projections S := t₀.starMul_mem_dProj
  have hp_idem : p.1 * p.1 = p.1 := p.2.1
  have hq_idem : q.1 * q.1 = q.1 := q.2.1
  have hRt_pq : GreenR (t.val.val * pq'.val) t.val.val := by
    obtain ⟨hRt_mem, _⟩ := (ruskucAct_eq_some_iff ctx.rep_hinj).mp hact_pq
    have hRt : GreenR (ctx.rep j * of (pgFromIGRels S) pq') (ctx.rep j) :=
      (mem_greenRClass_iff.mp hRt_mem).trans (ctx.rep_greenR j).symm
    have hLt_pi : GreenL (ctx.π (ctx.rep j)) t.val.val := by
      have hL := (ctx.rep_greenL_of t htL).map ctx.π; rwa [ctx.hπ_of] at hL
    exact greenR_mul_right_of_greenL hLt_pi (by simpa only [map_mul, ctx.hπ_of] using hRt.map ctx.π)
  have hRt_p : GreenR (t.val.val * p.1) t.val.val := by
    refine ⟨greenRLE_mul_right t.val.val p.1, ?_⟩
    obtain ⟨v, hv⟩ := hRt_pq.2; refine ⟨(q.1 : WithOne S) * v, ?_⟩
    simpa only [pq', WithOne.coe_mul, mul_assoc] using hv
  have htpt : t.val.val * p.1 * t.val.val = t.val.val := by
    have h := greenR_mul_right_of_proj_greenR ht_proj hRt_p
    rwa [p.2.2, mul_assoc t.val.val p.1 p.1, hp_idem] at h
  have htpt' : t.val.val * (p.1 * t.val.val) = t.val.val := by simpa only [mul_assoc] using htpt
  have htpt_r : ∀ x : S, t.val.val * (p.1 * (t.val.val * x)) = t.val.val * x := fun x ↦ by
    have h := congrArg (· * x) htpt'; simpa only [mul_assoc] using h
  have htpqpt : t.val.val * p.1 * q.1 * p.1 * t.val.val = t.val.val := by
    have h := greenR_mul_right_of_proj_greenR ht_proj hRt_pq
    change t.val.val * (p.1 * q.1) * star (p.1 * q.1) * t.val.val = t.val.val at h
    rw [star_mul, p.2.2, q.2.2] at h
    simpa only [mul_assoc, ← mul_assoc q.1 q.1, hq_idem] using h
  have htpqpt' : t.val.val * (p.1 * (q.1 * (p.1 * t.val.val))) = t.val.val := by
    simpa only [mul_assoc] using htpqpt
  have htpqpt_r : ∀ x : S, t.val.val * (p.1 * (q.1 * (p.1 * (t.val.val * x)))) = t.val.val * x :=
    fun x ↦ by have h := congrArg (· * x) htpqpt'; simpa only [mul_assoc] using h
  have hp_r : ∀ x : S, p.1 * (p.1 * x) = p.1 * x := fun x ↦ by rw [← mul_assoc, hp_idem]
  have hq_r : ∀ x : S, q.1 * (q.1 * x) = q.1 * x := fun x ↦ by rw [← mul_assoc, hq_idem]
  have hpq_idem : (p.1 * q.1) * (p.1 * q.1) = p.1 * q.1 := pq'.isIdempotent.eq
  have hpq_r : ∀ x : S, p.1 * (q.1 * (p.1 * (q.1 * x))) = p.1 * (q.1 * x) := fun x ↦ by
    have h := congrArg (· * x) hpq_idem; simpa only [mul_assoc] using h
  have hqp_idem : (q.1 * p.1) * (q.1 * p.1) = q.1 * p.1 :=
    (RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections q.2 p.2).eq
  have hqp_r : ∀ x : S, q.1 * (p.1 * (q.1 * (p.1 * x))) = q.1 * (p.1 * x) := fun x ↦ by
    have h := congrArg (· * x) hqp_idem; simpa only [mul_assoc] using h
  -- `pt = p * t`, `ptp = p * t * p`
  have hid_pt : IsIdempotentElem (p.1 * t.val.val) := by
    change (p.1 * t.val.val) * (p.1 * t.val.val) = p.1 * t.val.val
    simp only [mul_assoc, htpt']
  have hL_pt_t : GreenL (p.1 * t.val.val) t.val.val :=
    ⟨⟨p.1, (WithOne.coe_mul _ _).symm⟩,
     ⟨t.val.val, by rw [← WithOne.coe_mul, WithOne.coe_inj, htpt']⟩⟩
  let pt : DIdempotent e₀ := ⟨⟨p.1 * t.val.val, hid_pt⟩, hL_pt_t.greenD.trans t.greenD⟩
  have hid_ptp : IsIdempotentElem (p.1 * t.val.val * p.1) := by
    change (p.1 * t.val.val * p.1) * (p.1 * t.val.val * p.1) = p.1 * t.val.val * p.1
    simp only [mul_assoc, hp_r, htpt_r]
  have hR_ptp_pt : GreenR (p.1 * t.val.val * p.1) (p.1 * t.val.val) :=
    ⟨⟨p.1, (WithOne.coe_mul _ _).symm⟩, ⟨t.val.val, by
      rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [mul_assoc, htpt']⟩⟩
  let ptp : DIdempotent e₀ :=
    ⟨⟨p.1 * t.val.val * p.1, hid_ptp⟩, hR_ptp_pt.greenD.trans pt.greenD⟩
  have hp_pt : p.1 * pt.val.val = pt.val.val := by
    change p.1 * (p.1 * t.val.val) = p.1 * t.val.val; rw [← mul_assoc, hp_idem]
  have hpt_L : pt.lVertex = j := (DIdempotent.lVertex_eq_iff.mpr hL_pt_t).trans htL
  have hptp_L : ptp.lVertex = j₁ := Option.some.inj
    ((ctx.ruskucAct_of_elimWitness (u₂ := ptp)
      (DIdempotent.rVertex_eq_iff.mpr hR_ptp_pt.symm) hpt_L hp_pt rfl).symm.trans hj₁)
  -- `q_ptp = q * ptp`, `qptpq = q * ptp * q`
  have hid_qptp : IsIdempotentElem (q.1 * ptp.val.val) := by
    change (q.1 * (p.1 * t.val.val * p.1)) * (q.1 * (p.1 * t.val.val * p.1)) =
      q.1 * (p.1 * t.val.val * p.1)
    simp only [mul_assoc, htpqpt_r]
  have hL_qptp_ptp : GreenL (q.1 * ptp.val.val) ptp.val.val :=
    ⟨⟨q.1, (WithOne.coe_mul _ _).symm⟩, ⟨ptp.val.val, by
      rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [ptp, mul_assoc, htpqpt_r]⟩⟩
  let q_ptp : DIdempotent e₀ :=
    ⟨⟨q.1 * ptp.val.val, hid_qptp⟩, hL_qptp_ptp.greenD.trans ptp.greenD⟩
  have hid_qptpq : IsIdempotentElem (q.1 * ptp.val.val * q.1) := by
    change (q.1 * ptp.val.val * q.1) * (q.1 * ptp.val.val * q.1) = q.1 * ptp.val.val * q.1
    simp only [ptp, mul_assoc, hq_r, htpqpt_r]
  have hR_qptpq_qptp : GreenR (q.1 * ptp.val.val * q.1) (q.1 * ptp.val.val) :=
    ⟨⟨q.1, (WithOne.coe_mul _ _).symm⟩, ⟨ptp.val.val, by
      rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [ptp, mul_assoc, htpqpt_r]⟩⟩
  let qptpq : DIdempotent e₀ :=
    ⟨⟨q.1 * ptp.val.val * q.1, hid_qptpq⟩, hR_qptpq_qptp.greenD.trans q_ptp.greenD⟩
  have hq_qptp : q.1 * q_ptp.val.val = q_ptp.val.val := by
    change q.1 * (q.1 * ptp.val.val) = q.1 * ptp.val.val; rw [← mul_assoc, hq_idem]
  have hqptpq_L : qptpq.lVertex = l := Option.some.inj
    ((ctx.ruskucAct_of_elimWitness (u₂ := qptpq)
      (DIdempotent.rVertex_eq_iff.mpr hR_qptpq_qptp.symm)
      ((DIdempotent.lVertex_eq_iff.mpr hL_qptp_ptp).trans hptp_L) hq_qptp rfl).symm.trans hl)
  -- `pqpt = p * q * p * t`, `pqpq = pqpt * (p * q)`
  have hid_pqpt : IsIdempotentElem (p.1 * q.1 * p.1 * t.val.val) := by
    change (p.1 * q.1 * p.1 * t.val.val) * (p.1 * q.1 * p.1 * t.val.val) =
      p.1 * q.1 * p.1 * t.val.val
    simp only [mul_assoc, htpqpt']
  have hL_pqpt_t : GreenL (p.1 * q.1 * p.1 * t.val.val) t.val.val :=
    ⟨⟨((p.1 * q.1 * p.1 : S) : WithOne S), by simp only [WithOne.coe_mul, mul_assoc]⟩,
     ⟨t.val.val, by rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [mul_assoc, htpqpt']⟩⟩
  let pqpt : DIdempotent e₀ := ⟨⟨p.1 * q.1 * p.1 * t.val.val, hid_pqpt⟩,
    hL_pqpt_t.greenD.trans t.greenD⟩
  have hpq_pqpt : pq'.val * pqpt.val.val = pqpt.val.val := by
    change (p.1 * q.1) * (p.1 * q.1 * p.1 * t.val.val) = p.1 * q.1 * p.1 * t.val.val
    simp only [mul_assoc, hpq_r]
  have hid_pqpq :=
    (biorderR_iff (e := pqpt.val) (f := pq').mpr hpq_pqpt.symm).isBasicPair.isIdempotentElem_mul
  have hR_pqpq_pqpt : GreenR (pqpt.val.val * (p.1 * q.1)) pqpt.val.val :=
    ⟨⟨pq'.val, (WithOne.coe_mul _ _).symm⟩, ⟨pt.val.val, by
      rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [pqpt, pt, mul_assoc, htpqpt']⟩⟩
  let pqpq : DIdempotent e₀ := ⟨⟨pqpt.val.val * (p.1 * q.1), hid_pqpq⟩,
    hR_pqpq_pqpt.greenD.trans pqpt.greenD⟩
  have hpqpt_L : pqpt.lVertex = j := (DIdempotent.lVertex_eq_iff.mpr hL_pqpt_t).trans htL
  have hpqpq_L : pqpq.lVertex = l := Option.some.inj
    ((ctx.ruskucAct_of_elimWitness (u₂ := pqpq)
      (DIdempotent.rVertex_eq_iff.mpr hR_pqpq_pqpt.symm)
      hpqpt_L hpq_pqpt rfl).symm.trans hact_pq)
  -- Intermediate singular-square idempotents `pqptp`, `qptpqp`, `pqptpqp`
  have hid_pqptp : IsIdempotentElem (pqpt.val.val * p.1) := by
    change (p.1 * q.1 * p.1 * t.val.val * p.1) * (p.1 * q.1 * p.1 * t.val.val * p.1) =
      p.1 * q.1 * p.1 * t.val.val * p.1
    simp only [mul_assoc, hp_r, htpqpt_r]
  have hR_pqptp_pqpt : GreenR (pqpt.val.val * p.1) pqpt.val.val :=
    ⟨⟨p.1, (WithOne.coe_mul _ _).symm⟩, ⟨t.val.val, by
      rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [pqpt, mul_assoc, htpt']⟩⟩
  let pqptp : DIdempotent e₀ := ⟨⟨pqpt.val.val * p.1, hid_pqptp⟩,
    hR_pqptp_pqpt.greenD.trans pqpt.greenD⟩
  have hid_qptpqp : IsIdempotentElem (qptpq.val.val * p.1) := by
    change (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1) *
        (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1) =
      q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1
    simp only [mul_assoc, hqp_r, htpqpt_r]
  have hR_qptpqp_qptp : GreenR (qptpq.val.val * p.1) q_ptp.val.val :=
    ⟨⟨((q.1 * p.1 : S) : WithOne S), by
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        change q.1 * (p.1 * t.val.val * p.1) * (q.1 * p.1) =
          q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1
        simp only [mul_assoc]⟩,
     ⟨((t.val.val * p.1 : S) : WithOne S), by
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        simp only [qptpq, q_ptp, ptp, mul_assoc, htpqpt_r]⟩⟩
  let qptpqp : DIdempotent e₀ := ⟨⟨qptpq.val.val * p.1, hid_qptpqp⟩,
    hR_qptpqp_qptp.greenD.trans q_ptp.greenD⟩
  have hid_pqptpqp : IsIdempotentElem (p.1 * qptpqp.val.val) := by
    change (p.1 * (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1)) *
        (p.1 * (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1)) =
      p.1 * (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1)
    simp only [mul_assoc, hp_r, hqp_r, htpqpt_r]
  have hR_pqptpqp_pqptp : GreenR (p.1 * qptpqp.val.val) pqptp.val.val := by
    have h1 : p.1 * q_ptp.val.val = pqptp.val.val := by
      change p.1 * (q.1 * (p.1 * t.val.val * p.1)) = p.1 * q.1 * p.1 * t.val.val * p.1
      simp only [mul_assoc]
    simpa only [h1] using hR_qptpqp_qptp.mul_left p.1
  let pqptpqp : DIdempotent e₀ := ⟨⟨p.1 * qptpqp.val.val, hid_pqptpqp⟩,
    hR_pqptpqp_pqptp.greenD.trans pqptp.greenD⟩
  -- Step 1: LR square `⟨pt, ptp, pqpt, pqptp⟩` with `p.1`
  have hL_pt_pqpt : GreenL pt.val.val pqpt.val.val :=
    ⟨⟨pt.val.val, by
        rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [pt, pqpt, mul_assoc, htpqpt']⟩,
     ⟨((p.1 * q.1 : S) : WithOne S), by
        rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [pt, pqpt, mul_assoc]⟩⟩
  have hsq1 : IsLRSingularSquareWith pt.val.val ptp.val.val pqpt.val.val pqptp.val.val p.1 :=
    ⟨⟨pt.val.isIdempotent, ptp.val.isIdempotent, pqpt.val.isIdempotent, pqptp.val.isIdempotent,
      hR_ptp_pt.symm, hR_pqptp_pqpt.symm, hL_pt_pqpt, hL_pt_pqpt.mul_right p.1⟩,
     p.2.1, hp_pt,
     by change p.1 * (p.1 * q.1 * p.1 * t.val.val) = p.1 * q.1 * p.1 * t.val.val
        simp only [← mul_assoc, hp_idem], rfl, rfl⟩
  have hL1 : (PresentedGroup.of pt : PresentedGroup relsG)⁻¹ * PresentedGroup.of ptp =
      (PresentedGroup.of pqpt)⁻¹ * PresentedGroup.of pqptp := by
    have h := PresentedGroup.one_of_mem
      (hsq_sub ⟨pt, ptp, pqpt, pqptp, Or.inl ⟨p.1, hsq1⟩, rfl⟩)
    simp only [map_mul, map_inv] at h; exact eq_of_mul_inv_eq_one h
  -- Step 2: UD square `⟨q_ptp, qptpqp, pqptp, pqptpqp⟩` with `p.1`
  have hL_qptp_pqptp : GreenL q_ptp.val.val pqptp.val.val :=
    ⟨⟨q.1, by
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        have hqp : q.1 * (p.1 * (q.1 * p.1)) = q.1 * p.1 := by
          simpa only [mul_assoc] using hqp_idem
        calc q.1 * (p.1 * q.1 * p.1 * t.val.val * p.1) =
              q.1 * (p.1 * (q.1 * p.1)) * (t.val.val * p.1) := by simp only [mul_assoc]
          _ = q_ptp.val.val := by rw [hqp]; simp only [q_ptp, ptp, mul_assoc]⟩,
     ⟨p.1, by
        rw [← WithOne.coe_mul, WithOne.coe_inj]; simp only [q_ptp, ptp, pqptp, pqpt, mul_assoc]⟩⟩
  have hL_qptpqp_pqptpqp : GreenL qptpqp.val.val pqptpqp.val.val :=
    ⟨⟨q.1, by
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        have hqp : q.1 * (p.1 * (q.1 * p.1)) = q.1 * p.1 := by
          simpa only [mul_assoc] using hqp_idem
        calc q.1 * pqptpqp.val.val =
              q.1 * (p.1 * (q.1 * p.1)) * (t.val.val * p.1 * q.1 * p.1) := by
                simp only [pqptpqp, qptpqp, qptpq, ptp, mul_assoc]
          _ = qptpqp.val.val := by
            rw [hqp]; simp only [qptpqp, qptpq, ptp, mul_assoc]⟩,
     ⟨p.1, (WithOne.coe_mul _ _).symm⟩⟩
  have hsq2 :
      IsUDSingularSquareWith q_ptp.val.val qptpqp.val.val pqptp.val.val pqptpqp.val.val p.1 :=
    ⟨⟨q_ptp.val.isIdempotent, qptpqp.val.isIdempotent, pqptp.val.isIdempotent,
      pqptpqp.val.isIdempotent, hR_qptpqp_qptp.symm, hR_pqptpqp_pqptp.symm, hL_qptp_pqptp,
      hL_qptpqp_pqptpqp⟩,
     p.2.1,
     by change q.1 * (p.1 * t.val.val * p.1) * p.1 = q.1 * (p.1 * t.val.val * p.1)
        simp only [mul_assoc, hp_idem],
     by change q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1 * p.1 =
          q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1
        simp only [mul_assoc, hp_idem],
     by change p.1 * (q.1 * (p.1 * t.val.val * p.1)) = p.1 * q.1 * p.1 * t.val.val * p.1
        simp only [mul_assoc],
     rfl⟩
  have hL2 : (PresentedGroup.of q_ptp : PresentedGroup relsG)⁻¹ * PresentedGroup.of qptpqp =
      (PresentedGroup.of pqptp)⁻¹ * PresentedGroup.of pqptpqp := by
    have h := PresentedGroup.one_of_mem
      (hsq_sub ⟨q_ptp, qptpqp, pqptp, pqptpqp, Or.inr (Or.inr (Or.inl ⟨p.1, hsq2⟩)), rfl⟩)
    simp only [map_mul, map_inv] at h; exact eq_of_mul_inv_eq_one h
  -- Step 3: `pgConjRels` at `qptpqp`
  have hstar_qptpqp : qptpqp.starIdem = pqpq := DIdempotent.ext <| IdempotentPoset.ext <| by
    change star (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1) =
      p.1 * q.1 * p.1 * t.val.val * (p.1 * q.1)
    simp only [star_mul, p.2.2, q.2.2, ht_proj.2, mul_assoc]
  have hmulStar_qptpqp : qptpqp.mulStar = qptpq := DIdempotent.ext <| IdempotentPoset.ext <| by
    change (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1) *
        star (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1) = q.1 * (p.1 * t.val.val * p.1) * q.1
    simp only [star_mul, p.2.2, q.2.2, ht_proj.2, mul_assoc, hp_r, hqp_r, htpqpt_r]
  have hstarMul_qptpqp : qptpqp.starMul = pqptpqp := DIdempotent.ext <| IdempotentPoset.ext <| by
    change star (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1) *
        (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1) =
      p.1 * (q.1 * (p.1 * t.val.val * p.1) * q.1 * p.1)
    simp only [star_mul, p.2.2, q.2.2, ht_proj.2, mul_assoc, hq_r, htpqpt_r]
  have hL3 : (PresentedGroup.of qptpq : PresentedGroup relsG)⁻¹ * PresentedGroup.of qptpqp =
      (PresentedGroup.of pqpq)⁻¹ * PresentedGroup.of pqptpqp := by
    have h := PresentedGroup.one_of_mem (hconj_sub ⟨qptpqp, rfl⟩)
    simp only [map_mul, map_inv] at h
    rw [hmulStar_qptpqp, hstar_qptpqp, hstarMul_qptpqp] at h
    exact eq_of_mul_inv_eq_one h
  have hL3_inv : (PresentedGroup.of qptpqp : PresentedGroup relsG)⁻¹ * PresentedGroup.of qptpq =
      (PresentedGroup.of pqptpqp)⁻¹ * PresentedGroup.of pqpq := by
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv hL3
  have h23 : (PresentedGroup.of q_ptp : PresentedGroup relsG)⁻¹ * PresentedGroup.of qptpq =
      (PresentedGroup.of pqptp)⁻¹ * PresentedGroup.of pqpq := by
    calc (PresentedGroup.of q_ptp : PresentedGroup relsG)⁻¹ * PresentedGroup.of qptpq =
          ((PresentedGroup.of q_ptp)⁻¹ * PresentedGroup.of qptpqp) *
            ((PresentedGroup.of qptpqp)⁻¹ * PresentedGroup.of qptpq) := by
              simp only [mul_assoc, mul_inv_cancel_left]
      _ = ((PresentedGroup.of pqptp)⁻¹ * PresentedGroup.of pqptpqp) *
            ((PresentedGroup.of pqptpqp)⁻¹ * PresentedGroup.of pqpq) := by rw [hL2, hL3_inv]
      _ = (PresentedGroup.of pqptp)⁻¹ * PresentedGroup.of pqpq := by
              simp only [mul_assoc, mul_inv_cancel_left]
  rw [ctx.elimGen_eq hsq_sub (p := ⟨(j, p'), hp_ne⟩) hj₁
      (DIdempotent.rVertex_eq_iff.mpr hR_ptp_pt.symm) hpt_L hptp_L hp_pt rfl,
    ctx.elimGen_eq hsq_sub (p := ⟨(j₁, q'), hq_ne⟩) hl
      (DIdempotent.rVertex_eq_iff.mpr hR_qptpq_qptp.symm)
      ((DIdempotent.lVertex_eq_iff.mpr hL_qptp_ptp).trans hptp_L) hqptpq_L hq_qptp rfl,
    ctx.elimGen_eq hsq_sub (p := ⟨(j, pq'), hpq_ne⟩) hact_pq
      (DIdempotent.rVertex_eq_iff.mpr hR_pqpq_pqpt.symm) hpqpt_L hpqpq_L hpq_pqpt rfl,
    hL1, h23]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- **Singular-square presentation for maximal subgroups of $\mathrm{PG}(P)$** (`thm:pgmaxq`,
general spanning tree): for any regular $*$-semigroup $S$, projection $p_0 \in P(S)$ with
$e_0 = p_0 \in E(S)$, and spanning tree $T$ of $\mathrm{GH}(D_{e_0})$, the maximal subgroup
$H_{x_{p_0}} \le \mathrm{PG}(P(S))$ is isomorphic to
`PresentedGroup (oneRels (treeEdges T) ∪ pgConjRels e₀ ∪ sqRels e₀)`. -/
noncomputable def pgMaximalSubgroupMulEquivSingularSquareConj {S : Type*} [RegularStarSemigroup S]
    (p₀ : RegularStarSemigroup.projections S)
    {T : SimpleGraph (GHVertex (⟨p₀.1, p₀.2.1⟩ : IdempotentPoset S))}
    (hTle : T ≤ grahamHoughtonGraph S ⟨p₀.1, p₀.2.1⟩) (hT : T.IsTree) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      PresentedGroup (oneRels (treeEdges T) ∪ pgConjRels ⟨p₀.1, p₀.2.1⟩ ∪ sqRels ⟨p₀.1, p₀.2.1⟩) :=
  let e₀ : IdempotentPoset S := ⟨p₀.1, p₀.2.1⟩
  let ctx : IdempotentElimEnv e₀ T (pgFromIGRels S) :=
    { hTle := hTle
      hT := hT
      hsub := Set.subset_union_left
      π := pgProjHom.comp freeProjectionSemigroupMulEquivFromIG.symm.toMulHom
      hπ_of := fun e ↦ by
        change pgProjHom (freeProjectionSemigroupMulEquivFromIG.symm (pgFromIGOf e)) = e.val
        rw [freeProjectionSemigroupMulEquivFromIG_symm_pgFromIGOf, pgProjHom_pgFactor]
      hLift := fun a b _ _ ↦ by
        change GreenL a b ↔ GreenL (pgProjHom (freeProjectionSemigroupMulEquivFromIG.symm a))
          (pgProjHom (freeProjectionSemigroupMulEquivFromIG.symm b))
        rw [← greenL_iff_pgProjHom]
        exact ⟨fun h ↦ h.map freeProjectionSemigroupMulEquivFromIG.symm.toMulHom, fun h ↦ by
          let a' : FreeProjectionFromIG S := a
          let b' : FreeProjectionFromIG S := b
          have h1 := h.map freeProjectionSemigroupMulEquivFromIG.toMulHom
          change GreenL (freeProjectionSemigroupMulEquivFromIG
              (freeProjectionSemigroupMulEquivFromIG.symm a'))
            (freeProjectionSemigroupMulEquivFromIG
              (freeProjectionSemigroupMulEquivFromIG.symm b')) at h1
          rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
          exact h1⟩ }
  let relsG := oneRels (treeEdges T) ∪ pgConjRels e₀ ∪ sqRels e₀
  let h1 : oneRels (treeEdges T) ⊆ relsG := Set.subset_union_left.trans Set.subset_union_left
  let hsq : sqRels e₀ ⊆ relsG := Set.subset_union_right
  let eFromIG :
      IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
        IdempotentPoset.MaximalSubgroup ctx.eR₀ :=
    { toFun := fun x ↦ ⟨freeProjectionSemigroupMulEquivFromIG x.val, by
        change GreenH (freeProjectionSemigroupMulEquivFromIG x.val) (pgFromIGOf e₀)
        rw [← freeProjectionSemigroupMulEquivFromIG_pgOf p₀]
        exact x.mem.map freeProjectionSemigroupMulEquivFromIG.toMulHom⟩
      invFun := fun y ↦ ⟨freeProjectionSemigroupMulEquivFromIG.symm y.val, by
        have h := y.mem.map freeProjectionSemigroupMulEquivFromIG.symm.toMulHom
        change GreenH (freeProjectionSemigroupMulEquivFromIG.symm y.val)
          (freeProjectionSemigroupMulEquivFromIG.symm (pgFromIGOf e₀)) at h
        rw [freeProjectionSemigroupMulEquivFromIG_symm_pgFromIGOf,
          pgFactor_of_mem_projections] at h
        exact mem_greenHClass_iff.mpr h⟩
      left_inv := fun x ↦ IdempotentPoset.MaximalSubgroup.ext
        (freeProjectionSemigroupMulEquivFromIG.symm_apply_apply x.val)
      right_inv := fun y ↦ IdempotentPoset.MaximalSubgroup.ext
        (freeProjectionSemigroupMulEquivFromIG.apply_symm_apply y.val)
      map_mul' := fun x y ↦ IdempotentPoset.MaximalSubgroup.ext
        (freeProjectionSemigroupMulEquivFromIG.map_mul x.val y.val) }
  let ePres : IdempotentPoset.MaximalSubgroup ctx.eR₀ ≃* PresentedGroup relsG :=
    ctx.sharedRuskucEquiv h1 hsq
      (fun j u v huv hu hv ↦ by
        rcases mem_pgFromIGRels_iff.mp huv with huv_ig | ⟨p, q, rfl, rfl⟩
        · exact ctx.elimGen_idempotentGenRels hsq j huv_ig hu hv
        · exact ctx.elimGen_lift_of_mul huv hu hv fun hj₁ hl hact_pq ↦
            pg_extra_rel_eq ctx hj₁ hl hact_pq)
      (fun r hr ↦ by
        have ⟨h1_map, hsq_map⟩ := ctx.presGenMap_oneRels_and_sqRels
        rcases hr with (⟨e, he, rfl⟩ | ⟨e, rfl⟩) | ⟨e, f, g, h, hsq', rfl⟩
        · simpa only [FreeGroup.lift_apply_of] using h1_map e he
        · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
          have hse : star e.val.val * star e.val.val = star e.val.val := by
            rw [← star_mul, e.val.isIdempotent.eq]
          have hR_star : e.starIdem.rVertex = e.starMul.rVertex := DIdempotent.rVertex_starIdem e
          have h_star1 : e.starMul.val.val * e.starIdem.val.val = e.starIdem.val.val :=
            RegularStarSemigroup.star_mul_self_mul_star e.val.val
          have h_star2 : e.starIdem.val.val * e.starMul.val.val = e.starMul.val.val := by
            change star e.val.val * (star e.val.val * e.val.val) = star e.val.val * e.val.val
            rw [← mul_assoc, hse]
          have hact_star := ctx.ruskucAct_of_elimWitness hR_star rfl h_star1 h_star2
          have hact_lhs : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj
              e.mulStar.lVertex ↑(of (pgFromIGRels S) e.starMul.val) = some e.starMul.lVertex := by
            rw [← DIdempotent.lVertex_starIdem e]; exact hact_star
          have hne_rhs : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj
              e.starIdem.lVertex ↑(of (pgFromIGRels S) e.starMul.val) ≠ none :=
            hact_star ▸ Option.some_ne_none _
          have hne_lhs : ruskucAct (of (pgFromIGRels S) e₀) ctx.rep ctx.rep_hsurj
              e.mulStar.lVertex ↑(of (pgFromIGRels S) e.starMul.val) ≠ none :=
            hact_lhs ▸ Option.some_ne_none _
          have hmem : (FreeSemigroup.of e.mulStar.val * FreeSemigroup.of e.starMul.val,
              FreeSemigroup.of e.val) ∈ pgFromIGRels S :=
            mem_pgFromIGRels_iff.mpr (Or.inr ⟨⟨_, e.mulStar_mem_dProj⟩, ⟨_, e.starMul_mem_dProj⟩,
              rfl, congrArg FreeSemigroup.of (IdempotentPoset.ext
                (RegularStarSemigroup.mul_star_mul_star_mul_of_isIdempotentElem
                  e.val.isIdempotent).symm)⟩)
          have hmul := ctx.of_genOfDIdem_mul_eq (DIdempotent.rVertex_mulStar e)
            hmem hact_lhs hne_lhs
          have hgen_mid : (⟨(e.mulStar.lVertex, e.starMul.val), hne_lhs⟩ : ctx.Gen) =
              ⟨(e.starIdem.lVertex, e.starMul.val), hne_rhs⟩ :=
            Subtype.ext (Prod.ext (DIdempotent.lVertex_starIdem e).symm rfl)
          rw [ctx.ruskuc_elim_eq hR_star h_star1 h_star2 hne_rhs, ← hgen_mid,
            eq_inv_mul_iff_mul_eq.mpr hmul]
        · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
          exact hsq_map e f g h hsq')
  eFromIG.trans ePres

/-- On any spanning-tree edge `e ∈ treeEdges T`, the inverse of
`pgMaximalSubgroupMulEquivSingularSquareConj` kills `PresentedGroup.of e`. -/
@[simp] theorem pgMaximalSubgroupMulEquivSingularSquareConj_symm_of_treeEdges
    {S : Type*} [RegularStarSemigroup S] (p₀ : RegularStarSemigroup.projections S)
    {T : SimpleGraph (GHVertex (⟨p₀.1, p₀.2.1⟩ : IdempotentPoset S))}
    (hTle : T ≤ grahamHoughtonGraph S ⟨p₀.1, p₀.2.1⟩) (hT : T.IsTree)
    {e : DIdempotent ⟨p₀.1, p₀.2.1⟩} (he : e ∈ treeEdges T) :
    (pgMaximalSubgroupMulEquivSingularSquareConj p₀ hTle hT).symm (PresentedGroup.of e) = 1 := by
  have h1 : (PresentedGroup.of e : PresentedGroup
      (oneRels (treeEdges T) ∪ pgConjRels ⟨p₀.1, p₀.2.1⟩ ∪ sqRels ⟨p₀.1, p₀.2.1⟩)) = 1 :=
    PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨e, he, rfl⟩))
  rw [h1, map_one]

/-- Specialization of `thm:pgmaxq`: when `DProj e₀ ⊆ F`, the conjugation relators `pgConjRels e₀`
simplify to the inversion relators `invRels e₀`. -/
def pgConjEquivInv {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S)
    {F : Set (DIdempotent e₀)} (hProj : DProj e₀ ⊆ F) :
    PresentedGroup (oneRels F ∪ pgConjRels e₀ ∪ sqRels e₀) ≃*
      PresentedGroup (oneRels F ∪ invRels e₀ ∪ sqRels e₀) :=
  let G₁ := PresentedGroup (oneRels F ∪ pgConjRels e₀ ∪ sqRels e₀)
  let G₂ := PresentedGroup (oneRels F ∪ invRels e₀ ∪ sqRels e₀)
  let fwd : G₁ →* G₂ := PresentedGroup.toGroup (f := PresentedGroup.of) fun r hr ↦ by
    rcases hr with (⟨e, he, rfl⟩ | ⟨e, rfl⟩) | ⟨e, f, g, h, hsq, rfl⟩
    · have h1 : (PresentedGroup.of e : G₂) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨e, he, rfl⟩))
      simpa only [FreeGroup.lift_apply_of] using h1
    · have hm : (PresentedGroup.of e.mulStar : G₂) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨_, hProj e.mulStar_mem_dProj, rfl⟩))
      have hs : (PresentedGroup.of e.starMul : G₂) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨_, hProj e.starMul_mem_dProj, rfl⟩))
      have hi : (PresentedGroup.of e : G₂) * PresentedGroup.of e.starIdem = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨e, rfl⟩))
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hm, hs, inv_one, one_mul, mul_one]
      rw [eq_inv_of_mul_eq_one_left hi, inv_inv, inv_mul_cancel]
    · exact PresentedGroup.one_of_mem (Or.inr ⟨e, f, g, h, hsq, rfl⟩)
  let bwd : G₂ →* G₁ := PresentedGroup.toGroup (f := PresentedGroup.of) fun r hr ↦ by
    rcases hr with (⟨e, he, rfl⟩ | ⟨e, rfl⟩) | ⟨e, f, g, h, hsq, rfl⟩
    · have h1 : (PresentedGroup.of e : G₁) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨e, he, rfl⟩))
      simpa only [FreeGroup.lift_apply_of] using h1
    · have hm : (PresentedGroup.of e.mulStar : G₁) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨_, hProj e.mulStar_mem_dProj, rfl⟩))
      have hs : (PresentedGroup.of e.starMul : G₁) = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨_, hProj e.starMul_mem_dProj, rfl⟩))
      have hc : (PresentedGroup.of e.mulStar : G₁)⁻¹ * PresentedGroup.of e *
          ((PresentedGroup.of e.starIdem)⁻¹ * PresentedGroup.of e.starMul)⁻¹ = 1 :=
        PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨e, rfl⟩))
      simp only [hm, hs, inv_one, one_mul, mul_one, inv_inv] at hc
      simpa only [map_mul, FreeGroup.lift_apply_of] using hc
    · exact PresentedGroup.one_of_mem (Or.inr ⟨e, f, g, h, hsq, rfl⟩)
  fwd.toMulEquiv bwd (PresentedGroup.ext fun _ ↦ rfl) (PresentedGroup.ext fun _ ↦ rfl)

/-- `pgConjEquivInv` acts as the identity on generators `PresentedGroup.of e`. -/
@[simp] theorem pgConjEquivInv_of {S : Type*} [RegularStarSemigroup S] (e₀ : IdempotentPoset S)
    {F : Set (DIdempotent e₀)} (hProj : DProj e₀ ⊆ F) (e : DIdempotent e₀) :
    pgConjEquivInv e₀ hProj (PresentedGroup.of e) = PresentedGroup.of e := rfl

/-- `(pgConjEquivInv ...).symm` acts as the identity on generators `PresentedGroup.of e`. -/
@[simp] theorem pgConjEquivInv_symm_of {S : Type*} [RegularStarSemigroup S]
    (e₀ : IdempotentPoset S) {F : Set (DIdempotent e₀)} (hProj : DProj e₀ ⊆ F)
    (e : DIdempotent e₀) :
    (pgConjEquivInv e₀ hProj).symm (PresentedGroup.of e) = PresentedGroup.of e := rfl

/-- **Singular-square presentation for maximal subgroups of $\mathrm{PG}(P)$** (`thm:pgmaxq`,
when $P_D \subseteq T$): when `DProj e₀ ⊆ treeEdges T`, $H_{x_{p_0}} \le \mathrm{PG}(P(S))$ is
isomorphic to `PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀)`. -/
noncomputable def pgMaximalSubgroupMulEquivSingularSquareInv {S : Type*} [RegularStarSemigroup S]
    (p₀ : RegularStarSemigroup.projections S)
    {T : SimpleGraph (GHVertex (⟨p₀.1, p₀.2.1⟩ : IdempotentPoset S))}
    (hTle : T ≤ grahamHoughtonGraph S ⟨p₀.1, p₀.2.1⟩) (hT : T.IsTree)
    (hProj : DProj ⟨p₀.1, p₀.2.1⟩ ⊆ treeEdges T) :
    IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
      PresentedGroup (oneRels (treeEdges T) ∪ invRels ⟨p₀.1, p₀.2.1⟩ ∪ sqRels ⟨p₀.1, p₀.2.1⟩) :=
  (pgMaximalSubgroupMulEquivSingularSquareConj p₀ hTle hT).trans
    (pgConjEquivInv ⟨p₀.1, p₀.2.1⟩ hProj)

/-- On any spanning-tree edge `e ∈ treeEdges T`, the inverse of
`pgMaximalSubgroupMulEquivSingularSquareInv` kills `PresentedGroup.of e`. -/
@[simp] theorem pgMaximalSubgroupMulEquivSingularSquareInv_symm_of_treeEdges
    {S : Type*} [RegularStarSemigroup S] (p₀ : RegularStarSemigroup.projections S)
    {T : SimpleGraph (GHVertex (⟨p₀.1, p₀.2.1⟩ : IdempotentPoset S))}
    (hTle : T ≤ grahamHoughtonGraph S ⟨p₀.1, p₀.2.1⟩) (hT : T.IsTree)
    (hProj : DProj ⟨p₀.1, p₀.2.1⟩ ⊆ treeEdges T)
    {e : DIdempotent ⟨p₀.1, p₀.2.1⟩} (he : e ∈ treeEdges T) :
    (pgMaximalSubgroupMulEquivSingularSquareInv p₀ hTle hT hProj).symm
      (PresentedGroup.of e) = 1 := by
  rw [pgMaximalSubgroupMulEquivSingularSquareInv, MulEquiv.symm_trans_apply,
    pgConjEquivInv_symm_of, pgMaximalSubgroupMulEquivSingularSquareConj_symm_of_treeEdges _ _ _ he]

/-- Existence form of `thm:pgmaxq`: if $S$ is a projection-generated regular $*$-semigroup, then
for any $p_0 \in P(S)$ there exists a spanning tree $T$ of $\mathrm{GH}(D_{p_0})$ containing
$P_D$ and presenting $H_{x_{p_0}} \le \mathrm{PG}(P(S))$ via
`oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀`. -/
theorem exists_spanningTree_pgMaximalSubgroupMulEquivSingularSquareInv
    {S : Type*} [RegularStarSemigroup S]
    (hGen : Subsemigroup.closure (RegularStarSemigroup.projections S) = ⊤)
    (p₀ : RegularStarSemigroup.projections S) :
    let e₀ : IdempotentPoset S := ⟨p₀.1, p₀.2.1⟩
    ∃ T : SimpleGraph (GHVertex e₀), T ≤ grahamHoughtonGraph S e₀ ∧ T.IsTree ∧
      DProj e₀ ⊆ treeEdges T ∧
      Nonempty (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
        PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀)) := by
  let e₀ : IdempotentPoset S := ⟨p₀.1, p₀.2.1⟩
  obtain ⟨T, hTle, hT, hProj⟩ := exists_spanningTree_grahamHoughtonGraph_superset_dProj hGen e₀
  exact ⟨T, hTle, hT, hProj, ⟨pgMaximalSubgroupMulEquivSingularSquareInv p₀ hTle hT hProj⟩⟩

end PGPresentation

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

private lemma rectangularStarBand_greenD {n : ℕ} (x y : RectangularStarBand (Fin n)) :
    GreenD x y := by
  let z : RectangularStarBand (Fin n) := ⟨y.fst, x.snd⟩
  have hL : GreenL z x :=
    ⟨⟨(z : WithOne (RectangularStarBand (Fin n))),
        by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
     ⟨(x : WithOne (RectangularStarBand (Fin n))),
        by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩⟩
  have hR : GreenR z y :=
    ⟨⟨(z : WithOne (RectangularStarBand (Fin n))),
        by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩,
     ⟨(y : WithOne (RectangularStarBand (Fin n))),
        by rw [← WithOne.coe_mul, WithOne.coe_inj]; rfl⟩⟩
  exact ⟨z, hL.symm, hR⟩

private lemma rectangularStarBand_closure_projections {n : ℕ} :
    Subsemigroup.closure (RegularStarSemigroup.projections (RectangularStarBand (Fin n))) = ⊤ := by
  refine SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hx : x = ⟨x.fst, x.fst⟩ * ⟨x.snd, x.snd⟩ := rfl
  rw [hx]
  exact (Subsemigroup.closure _).mul_mem
    (Subsemigroup.subset_closure (RectangularStarBand.mem_projections_iff.mpr rfl))
    (Subsemigroup.subset_closure (RectangularStarBand.mem_projections_iff.mpr rfl))

private lemma rectangularStarBand_isRectangularBand (α : Type*) :
    IsRectangularBand (RectangularStarBand α) := fun _ _ ↦ rfl

/-- Concrete `[Nontrivial]` separation and non-vacuity witnesses for `thm:pgmaxq`:
1. On `B₂ = RectangularStarBand (Fin 2)`: `Nontrivial B₂`, `IG(E(B₂))` has nontrivial maximal
   subgroup, while the maximal subgroup of `PG(P(B₂))` collapses to a `Subsingleton` via
   `invRels`.
2. On `B₃ = RectangularStarBand (Fin 3)`: `Nontrivial B₃` and the maximal subgroup of
   `PG(P(B₃))` is `Nontrivial` (and isomorphic to the `invRels` singular-square presentation). -/
theorem exists_nontrivial_pg_collapse_and_nontrivial_subgroup :
    (let B₂ := RectangularStarBand (Fin 2)
     let p₀ : RegularStarSemigroup.projections B₂ := ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
     Nontrivial B₂ ∧
       Subsingleton (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩)) ∧
      (let B₃ := RectangularStarBand (Fin 3)
       let p₀ : RegularStarSemigroup.projections B₃ := ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
       let e₀ : IdempotentPoset B₃ := ⟨p₀.1, p₀.2.1⟩
       Nontrivial B₃ ∧
         Nontrivial (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩) ∧
         ∃ T : SimpleGraph (GHVertex e₀), T ≤ grahamHoughtonGraph B₃ e₀ ∧ T.IsTree ∧
           DProj e₀ ⊆ treeEdges T ∧
           Nonempty (IdempotentPoset.MaximalSubgroup ⟨pgOf p₀, pgOf_isIdempotentElem p₀⟩ ≃*
             PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀))) := by
  classical
  refine ⟨?_, ?_⟩
  · let B₂ := RectangularStarBand (Fin 2)
    let p₀ : RegularStarSemigroup.projections B₂ := ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
    let e₀ : IdempotentPoset B₂ := ⟨p₀.1, p₀.2.1⟩
    obtain ⟨T, hTle, hT, hProj, ⟨eqv⟩⟩ :=
      exists_spanningTree_pgMaximalSubgroupMulEquivSingularSquareInv
        (rectangularStarBand_closure_projections (n := 2)) p₀
    let eqD : DIdempotent e₀ ≃ Fin 2 × Fin 2 :=
      ⟨fun e ↦ (e.val.val.fst, e.val.val.snd),
        fun q ↦ ⟨⟨⟨q.1, q.2⟩, rfl⟩, rectangularStarBand_greenD _ _⟩,
        fun _ ↦ DIdempotent.ext (IdempotentPoset.ext (RectangularStarBand.ext rfl rfl)),
        fun ⟨_, _⟩ ↦ rfl⟩
    let eqP : DProj e₀ ≃ Fin 2 :=
      ⟨fun p ↦ p.1.val.val.fst,
        fun i ↦ ⟨⟨⟨⟨i, i⟩, rfl⟩, rectangularStarBand_greenD _ _⟩,
          RectangularStarBand.mem_projections_iff.mpr rfl⟩,
        fun p ↦ Subtype.ext <| DIdempotent.ext <| IdempotentPoset.ext <|
          RectangularStarBand.ext rfl (RectangularStarBand.mem_projections_iff.mp p.2).symm,
        fun _ ↦ rfl⟩
    have : Finite (DIdempotent e₀) := Finite.of_equiv _ eqD.symm
    have hRank := ncard_compl_treeEdges_regularStar_eq e₀ hTle hT
    rw [Nat.card_congr eqD, Nat.card_congr eqP, Nat.card_prod, Nat.card_fin] at hRank
    have hCardCompl : Nat.card {e : DIdempotent e₀ // e ∉ treeEdges T} = 1 := by omega
    have hSubG : Subsingleton
        (PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀)) := by
      have hid : MonoidHom.id
          (PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀)) = 1 := by
        refine PresentedGroup.ext fun e ↦ ?_
        change PresentedGroup.of e = 1
        by_cases he : e ∈ treeEdges T
        · exact PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨e, he, rfl⟩))
        · have hstar_mem : e.starIdem ∈ treeEdges T := by
            by_contra hstar_nmem
            have hne : (⟨e, he⟩ : {x : DIdempotent e₀ // x ∉ treeEdges T}) ≠
                ⟨e.starIdem, hstar_nmem⟩ := by
              intro heq
              have hv := congrArg (fun x : {y : DIdempotent e₀ // y ∉ treeEdges T} ↦ x.1.val.val)
                heq
              have hp : e ∈ DProj e₀ := by
                change e.val.val ∈ RegularStarSemigroup.projections B₂
                rw [RectangularStarBand.mem_projections_iff]
                exact (congrArg RectangularStarBand.fst hv).symm
              exact he (hProj hp)
            let ι : Fin 2 → {x : DIdempotent e₀ // x ∉ treeEdges T} :=
              fun i ↦ if i = 0 then ⟨e, he⟩ else ⟨e.starIdem, hstar_nmem⟩
            have hι : Function.Injective ι := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> dsimp [ι] at hab
              · rfl
              · exact absurd hab hne
              · exact absurd hab.symm hne
              · rfl
            have h2le : 2 ≤ Nat.card {x : DIdempotent e₀ // x ∉ treeEdges T} := by
              simpa only [Nat.card_fin] using Nat.card_le_card_of_injective ι hι
            omega
          have hinv : (PresentedGroup.of e :
              PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀)) *
                PresentedGroup.of e.starIdem = 1 :=
            PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨e, rfl⟩))
          have hs1 : (PresentedGroup.of e.starIdem :
              PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀)) = 1 :=
            PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨e.starIdem, hstar_mem, rfl⟩))
          simpa only [hs1, mul_one] using hinv
      exact ⟨fun x y ↦ (congrArg (fun f : _ →* _ ↦ f x) hid).trans
        (congrArg (fun f : _ →* _ ↦ f y) hid).symm⟩
    exact ⟨inferInstance, eqv.injective.subsingleton⟩
  · let B₃ := RectangularStarBand (Fin 3)
    let p₀ : RegularStarSemigroup.projections B₃ := ⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩
    let e₀ : IdempotentPoset B₃ := ⟨p₀.1, p₀.2.1⟩
    obtain ⟨T, hTle, hT, hProj, ⟨eqv⟩⟩ :=
      exists_spanningTree_pgMaximalSubgroupMulEquivSingularSquareInv
        (rectangularStarBand_closure_projections (n := 3)) p₀
    let eqD : DIdempotent e₀ ≃ Fin 3 × Fin 3 :=
      ⟨fun e ↦ (e.val.val.fst, e.val.val.snd),
        fun q ↦ ⟨⟨⟨q.1, q.2⟩, rfl⟩, rectangularStarBand_greenD _ _⟩,
        fun _ ↦ DIdempotent.ext (IdempotentPoset.ext (RectangularStarBand.ext rfl rfl)),
        fun ⟨_, _⟩ ↦ rfl⟩
    let eqP : DProj e₀ ≃ Fin 3 :=
      ⟨fun p ↦ p.1.val.val.fst,
        fun i ↦ ⟨⟨⟨⟨i, i⟩, rfl⟩, rectangularStarBand_greenD _ _⟩,
          RectangularStarBand.mem_projections_iff.mpr rfl⟩,
        fun p ↦ Subtype.ext <| DIdempotent.ext <| IdempotentPoset.ext <|
          RectangularStarBand.ext rfl (RectangularStarBand.mem_projections_iff.mp p.2).symm,
        fun _ ↦ rfl⟩
    have : Finite (DIdempotent e₀) := Finite.of_equiv _ eqD.symm
    have hRank := ncard_compl_treeEdges_regularStar_eq e₀ hTle hT
    rw [Nat.card_congr eqD, Nat.card_congr eqP, Nat.card_prod, Nat.card_fin] at hRank
    have hPart : Nat.card (treeEdges T) + Nat.card {e : DIdempotent e₀ // e ∉ treeEdges T} = 9 := by
      change Nat.card (treeEdges T) + Nat.card ↑(treeEdges T)ᶜ = 9
      rw [← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl (treeEdges T)), Nat.card_congr eqD,
        Nat.card_prod, Nat.card_fin]
    have hTree5 : Nat.card (treeEdges T) = 5 := by omega
    let f₁ : DIdempotent e₀ := ⟨⟨⟨0, 1⟩, rfl⟩, rectangularStarBand_greenD _ _⟩
    let f₂ : DIdempotent e₀ := ⟨⟨⟨0, 2⟩, rfl⟩, rectangularStarBand_greenD _ _⟩
    let f₃ : DIdempotent e₀ := ⟨⟨⟨1, 2⟩, rfl⟩, rectangularStarBand_greenD _ _⟩
    have hex_pair : ∃ e : DIdempotent e₀, e ∉ treeEdges T ∧ e.starIdem ∉ treeEdges T ∧
        e ≠ e.starIdem := by
      by_contra hnone
      push Not at hnone
      have h1 : f₁ ∈ treeEdges T ∨ f₁.starIdem ∈ treeEdges T := by
        by_contra hc; rw [not_or] at hc
        exact absurd (hnone f₁ hc.1 hc.2)
          (fun h ↦ by cases congrArg (fun x : DIdempotent e₀ ↦ x.val.val.fst) h)
      have h2 : f₂ ∈ treeEdges T ∨ f₂.starIdem ∈ treeEdges T := by
        by_contra hc; rw [not_or] at hc
        exact absurd (hnone f₂ hc.1 hc.2)
          (fun h ↦ by cases congrArg (fun x : DIdempotent e₀ ↦ x.val.val.fst) h)
      have h3 : f₃ ∈ treeEdges T ∨ f₃.starIdem ∈ treeEdges T := by
        by_contra hc; rw [not_or] at hc
        exact absurd (hnone f₃ hc.1 hc.2)
          (fun h ↦ by cases congrArg (fun x : DIdempotent e₀ ↦ x.val.val.fst) h)
      obtain ⟨x₁, hx₁⟩ : ∃ x : treeEdges T, x.1 = f₁ ∨ x.1 = f₁.starIdem :=
        h1.elim (fun h ↦ ⟨⟨f₁, h⟩, Or.inl rfl⟩) (fun h ↦ ⟨⟨f₁.starIdem, h⟩, Or.inr rfl⟩)
      obtain ⟨x₂, hx₂⟩ : ∃ x : treeEdges T, x.1 = f₂ ∨ x.1 = f₂.starIdem :=
        h2.elim (fun h ↦ ⟨⟨f₂, h⟩, Or.inl rfl⟩) (fun h ↦ ⟨⟨f₂.starIdem, h⟩, Or.inr rfl⟩)
      obtain ⟨x₃, hx₃⟩ : ∃ x : treeEdges T, x.1 = f₃ ∨ x.1 = f₃.starIdem :=
        h3.elim (fun h ↦ ⟨⟨f₃, h⟩, Or.inl rfl⟩) (fun h ↦ ⟨⟨f₃.starIdem, h⟩, Or.inr rfl⟩)
      let g : Fin 6 → treeEdges T := fun k ↦ match k with
        | 0 => ⟨eqP.symm 0, hProj (eqP.symm 0).2⟩
        | 1 => ⟨eqP.symm 1, hProj (eqP.symm 1).2⟩
        | 2 => ⟨eqP.symm 2, hProj (eqP.symm 2).2⟩
        | 3 => x₁
        | 4 => x₂
        | 5 => x₃
      let lbl : Fin 3 × Fin 3 → Fin 6 := fun p ↦
        if p.1 = p.2 then ⟨p.1.val, by omega⟩
        else if (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) then 3
        else if (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) then 4
        else 5
      have hg_inj : Function.Injective g :=
        Function.LeftInverse.injective (g := fun z : treeEdges T ↦ lbl (eqD z.1)) fun k ↦ by
          fin_cases k
          · rfl
          · rfl
          · rfl
          · rcases hx₁ with h | h
            · change lbl (eqD x₁.1) = 3; rw [h]; rfl
            · change lbl (eqD x₁.1) = 3; rw [h]; rfl
          · rcases hx₂ with h | h
            · change lbl (eqD x₂.1) = 4; rw [h]; rfl
            · change lbl (eqD x₂.1) = 4; rw [h]; rfl
          · rcases hx₃ with h | h
            · change lbl (eqD x₃.1) = 5; rw [h]; rfl
            · change lbl (eqD x₃.1) = 5; rw [h]; rfl
      have h6le : 6 ≤ Nat.card (treeEdges T) := by
        simpa only [Nat.card_fin] using Nat.card_le_card_of_injective g hg_inj
      omega
    obtain ⟨e, he_nmem, hestar_nmem, he_ne⟩ := hex_pair
    let φ : DIdempotent e₀ → Multiplicative ℤ := fun f ↦
      if f = e then Multiplicative.ofAdd (1 : ℤ)
      else if f = e.starIdem then Multiplicative.ofAdd (-1 : ℤ)
      else 1
    let ψ : PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀) →* Multiplicative ℤ :=
      PresentedGroup.toGroup (f := φ) fun r hr ↦ by
        rcases hr with (⟨f, hf, rfl⟩ | ⟨f, rfl⟩) | ⟨a, b, c, d, hsq, rfl⟩
        · simp only [FreeGroup.lift_apply_of, φ]
          split_ifs with hfe hfs
          · exact False.elim (he_nmem (hfe ▸ hf))
          · exact False.elim (hestar_nmem (hfs ▸ hf))
          · rfl
        · simp only [map_mul, FreeGroup.lift_apply_of]
          by_cases hfe : f = e
          · subst hfe
            simp only [φ, ite_eq_left, he_ne.symm, ↓reduceIte,
              ← ofAdd_add, add_neg_cancel, ofAdd_zero]
          · by_cases hfs : f = e.starIdem
            · subst hfs
              have hss : e.starIdem.starIdem = e :=
                DIdempotent.ext <| IdempotentPoset.ext <| star_star e.val.val
              simp only [φ, hss, ↓reduceIte, he_ne.symm, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
            · have hsf_e : f.starIdem ≠ e := fun h ↦ by
                have := congrArg DIdempotent.starIdem h
                have h1 : f.starIdem.starIdem = f :=
                  DIdempotent.ext <| IdempotentPoset.ext <| star_star f.val.val
                rw [h1] at this; exact hfs this
              have hsf_es : f.starIdem ≠ e.starIdem := fun h ↦ by
                have := congrArg DIdempotent.starIdem h
                have h1 : f.starIdem.starIdem = f :=
                  DIdempotent.ext <| IdempotentPoset.ext <| star_star f.val.val
                have h2 : e.starIdem.starIdem = e :=
                  DIdempotent.ext <| IdempotentPoset.ext <| star_star e.val.val
                rw [h1, h2] at this; exact hfe this
              dsimp only [φ]
              split_ifs <;> first | contradiction | exact mul_one 1
        · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
          rcases (rectangularStarBand_isRectangularBand (Fin 3)).eq_of_isSingularSquare hsq with
            hab | hac
          · have hcd := hsq.isIdempotentSquare.eq_top_iff_eq_bottom.mp hab
            rw [DIdempotent.ext (IdempotentPoset.ext hab),
              DIdempotent.ext (IdempotentPoset.ext hcd)]
            simp only [inv_mul_cancel, inv_one, mul_one]
          · have hbd := hsq.isIdempotentSquare.eq_left_iff_eq_right.mp hac
            rw [DIdempotent.ext (IdempotentPoset.ext hac),
              DIdempotent.ext (IdempotentPoset.ext hbd), mul_inv_cancel]
    have hNontrivG :
        Nontrivial (PresentedGroup (oneRels (treeEdges T) ∪ invRels e₀ ∪ sqRels e₀)) :=
      ⟨⟨PresentedGroup.of e, 1, fun h ↦ by
        have h1 := congrArg ψ h
        rw [map_one, PresentedGroup.toGroup.of] at h1
        dsimp [φ] at h1
        split_ifs at h1 with h_eq
        · exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
        · exact h_eq rfl⟩⟩
    exact ⟨inferInstance, eqv.symm.injective.nontrivial, T, hTle, hT, hProj, ⟨eqv⟩⟩

end NontrivialWitnesses

end Semigroup
