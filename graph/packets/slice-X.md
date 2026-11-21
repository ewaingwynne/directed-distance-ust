# Orchestrator packet X (coverage items added at merge; extractor = writer)

## Coverage

ITEM: inv:L1906:walk-law
KIND: definition
SOURCE: source/paper.txt#sec2.7-walk@L1906-L1912
DISPOSITION: NODE def:walkLaw
REASON: the one-sided infinite simple random walk Z on Z^2 encoding m_{0,infinity}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-global/sonnet

ITEM: inv:L2562:strong-markov
KIND: external
SOURCE: source/paper.txt#lem4.2-proof@L2562-L2564
DISPOSITION: NODE ext:strong-markov-walk
REASON: strong Markov property of Z invoked (also L2624, L2688; Lemma 3.4 L2041)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-global/sonnet

ITEM: inv:L2728:hewitt-savage
KIND: external
SOURCE: source/paper.txt#prop4.4-plan@L2728-L2730
DISPOSITION: NODE ext:hewitt-savage
REASON: Hewitt-Savage 0-1 law invoked (also L2960)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-global/sonnet

ITEM: inv:L3079:backward-martingale
KIND: external
SOURCE: source/paper.txt#prop4.4-proof@L3079-L3081
DISPOSITION: NODE ext:backward-martingale
REASON: backward martingale convergence theorem invoked
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-global/sonnet

ITEM: inv:L3408:slln
KIND: external
SOURCE: source/paper.txt#lem5.3-proof@L3408-L3410
DISPOSITION: NODE ext:slln
REASON: law of large numbers invoked (also L3426)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-global/sonnet

ITEM: inv:L3743:hoeffding
KIND: external
SOURCE: source/paper.txt#thm6.1-proof@L3743-L3745
DISPOSITION: NODE ext:hoeffding
REASON: Hoeffding's inequality invoked (also L3954)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-global/sonnet

ITEM: inv:L3832:stirling
KIND: external
SOURCE: source/paper.txt#thm6.2-proof@L3832-L3834
DISPOSITION: NODE ext:stirling
REASON: Stirling's formula (6.20) invoked (also L4818)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-global/sonnet

ITEM: inv:AUTO-5:horizontal-decoupling
KIND: claim
SOURCE: ERRATA.md#AUTO-5@L53-L56
DISPOSITION: NODE prop:3.5#horizontal-decoupling
REASON: AUTO-5 re-route of Prop 3.5 (no paper text): conditionally on the horizontal steps L, R are independent simple walks
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-C/sonnet

ITEM: inv:AUTO-5:ballot-bound
KIND: claim
SOURCE: ERRATA.md#AUTO-5@L53-L56
DISPOSITION: NODE prop:3.5#ballot-bound, prop:3.5#ballot-formula
REASON: AUTO-5: closed form of p(k) and the inequality p(k) >= 1/sqrt(2(k+1))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-C/sonnet

ITEM: inv:AUTO-5:amgm-bound
KIND: claim
SOURCE: ERRATA.md#AUTO-5@L53-L56
DISPOSITION: NODE prop:3.5#amgm-bound
REASON: AUTO-5: P[n in S] >= 1/(n+2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-C/sonnet

ITEM: inv:AUTO-5:route-ballot
KIND: claim
SOURCE: ERRATA.md#AUTO-5@L53-L56
DISPOSITION: NODE prop:3.5#route-ballot
REASON: AUTO-5 route of Prop 3.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: reviewer-C/sonnet
