# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Realizing graphs as core subgraphs

## Original statement

    For a finite simple connected undirected graph $H$, let $f_H(v)$ be the number of connected subgraphs of $H$ containing the vertex $v$. The subgraph core of $H$ is
    $$
    S_c(H)=\{v\in V(H)\mid \forall w\in V(H),\ f_H(w)\le f_H(v)\}.
    $$
    The core subgraph of $H$ is the induced subgraph $H[S_c(H)]$.
    
    Given any finite simple connected undirected graph $G$, does there exist a finite simple connected undirected graph $H$ such that $H[S_c(H)]\cong G$?

## Source or original work

    Dinesh Pandey and Kamal Lochan Patra, Some new central parts of connected graphs, arXiv preprint, 2 October 2021. Section Three, subsection Two, page Nine, Question Three dot Twenty-Eight. Definition Three dot Twenty-Three on the same page defines the subgraph core. The paragraph introducing the question defines the core subgraph. The opening paragraph of Section One on page One specifies the graph domain.

## Definitions and assumptions

    Both graphs have nonempty vertex sets. Each connected subgraph is specified by its vertex set and edge set. Single-vertex subgraphs are included and distinct edge sets on the same vertex set are counted separately. The host may have any finite order.
