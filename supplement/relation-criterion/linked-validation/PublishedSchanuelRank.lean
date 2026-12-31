module
public import OAI.NumberTheory.Transcendence.Schanuel
public import CyclePilotOpenAISchanuelInterface
public section
namespace RelationDecisionBridge
theorem linked_schanuel_rank : CyclePilotSchanuelRank.SchanuelRank :=
  CyclePilotOpenAISchanuelInterface.rank_of_published
    OAI.NumberTheory.Transcendence.schanuel
#print axioms linked_schanuel_rank
end RelationDecisionBridge
